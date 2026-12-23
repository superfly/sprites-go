package sprites

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"github.com/cenkalti/backoff/v5"
	"io"
	"maps"
	"mime"
	"net/http"
	"net/url"
	"reflect"
	"runtime/debug"
	"strconv"
	"strings"
	"sync"
	"time"
)

const apiVersionHeader = "Sprites-Api-Version"

// maxErrorBody is the most of an error response that is read.
const maxErrorBody = 1 << 20

type request struct {
	method      string
	path        string
	query       url.Values
	body        any
	contentType string
	accept      string
	security    []string
	errors      []errorType
}

// send sends r, retrying with backoff when the failure allows it.
func (c *Client) send(ctx context.Context, r request, opts []Option) (*http.Response, error) {
	cfg := c.config.with(opts)
	for _, segment := range strings.Split(r.path, "/")[1:] {
		switch segment {
		case "", ".", "..":
			return nil, fmt.Errorf("sprites: request path %q has an empty or dot segment", r.path)
		}
	}

	target := cfg.baseURL + r.path
	if len(r.query) > 0 {
		target += "?" + r.query.Encode()
	}

	var body io.Reader
	contentType := r.contentType
	switch b := r.body.(type) {
	case nil:
	case io.Reader:
		body = b
	default:
		data, err := json.Marshal(b)
		if err != nil {
			return nil, err
		}
		body = bytes.NewReader(data)
		contentType = "application/json"
	}

	req, err := http.NewRequestWithContext(ctx, r.method, target, body)
	if err != nil {
		return nil, err
	}
	req.Header = cfg.requestHeader(r.security)
	req.Header.Set("Accept", r.accept)
	if contentType != "" {
		req.Header.Set("Content-Type", contentType)
	}

	delay := &retryAfterBackOff{BackOff: &backoff.ExponentialBackOff{
		InitialInterval:     500 * time.Millisecond,
		RandomizationFactor: 0.5,
		Multiplier:          2,
		MaxInterval:         8 * time.Second,
	}}
	client, timeout := cfg.client(), cfg.attemptTimeout(r)
	if timeout > 0 && client.Timeout > 0 {
		override := *client
		override.Timeout = 0
		client = &override
	}

	first := true
	return backoff.Retry(
		ctx,
		func() (*http.Response, error) {
			if !first {
				next := req.Clone(ctx)
				// A lost response can mean a previous attempt already deleted the
				// Sprite. Do not attribute that absence to the initial request.
				if r.method == http.MethodDelete {
					next.Header.Del("Sprites-Delete-Policy")
				}
				if req.GetBody != nil {
					body, err := req.GetBody()
					if err != nil {
						return nil, backoff.Permanent(err)
					}
					next.Body = body
				}
				req = next
			}
			first = false

			attempt, cancel := attemptContext(ctx, timeout)
			resp, err := client.Do(req.WithContext(attempt))
			var apiErr *Error
			if err == nil && (resp.StatusCode < 200 || resp.StatusCode > 299) {
				data, _ := io.ReadAll(io.LimitReader(resp.Body, maxErrorBody))
				resp.Body.Close()
				apiErr = newError(resp, redact(data, req.Header, cfg), r.errors)
			}
			if err != nil || apiErr != nil {
				cancel()
			}
			switch {
			case err == nil && apiErr == nil:
				resp.Body = cancelOnClose{resp.Body, cancel}
				return resp, nil
			case !retryable(req, resp, err, apiErr):
				if apiErr != nil {
					return nil, backoff.Permanent(apiErr)
				}
				return nil, backoff.Permanent(err)
			}
			delay.after = retryAfter(resp)
			if apiErr != nil {
				return nil, apiErr
			}

			return nil, err
		},
		backoff.WithBackOff(delay),
		backoff.WithMaxTries(uint(max(cfg.maxRetries, 0))+1),
		backoff.WithMaxElapsedTime(0),
	)
}

// attemptTimeout returns how long each attempt at r may take, or 0 to leave that
// to the HTTP client. Streams and uploads can take any amount of time.
func (cfg config) attemptTimeout(r request) time.Duration {
	_, upload := r.body.(io.Reader)
	switch {
	case upload || r.accept == "application/x-ndjson":
		return 0
	case cfg.timeout != nil:
		return *cfg.timeout
	case cfg.httpClient.Timeout > 0:
		return 0
	}

	return defaultTimeout
}

// attemptContext returns ctx limited to timeout, or ctx itself if that is 0.
func attemptContext(ctx context.Context, timeout time.Duration) (context.Context, context.CancelFunc) {
	if timeout <= 0 {
		return ctx, func() {}
	}

	return context.WithTimeout(ctx, timeout)
}

// cancelOnClose is a response body that releases its request's context.
type cancelOnClose struct {
	io.ReadCloser
	cancel context.CancelFunc
}

// Close closes the body, then cancels the context.
func (b cancelOnClose) Close() error {
	defer b.cancel()
	return b.ReadCloser.Close()
}

// requestHeader returns the headers every request sends, with the first
// credential that matches security.
func (cfg config) requestHeader(security []string) http.Header {
	header := http.Header{}
	header.Set("User-Agent", strings.TrimSpace(cfg.userAgent+" "+sdkUserAgent()))
	maps.Copy(header, cfg.header)
	header.Set(apiVersionHeader, APIVersion)

	for _, scheme := range security {
		if cred, ok := cfg.credentials[scheme]; ok {
			header.Set(cred.header, cred.value)
			break
		}
	}

	return header
}

// sdkUserAgent is this package's User-Agent product, versioned from the
// binary's build info.
var sdkUserAgent = sync.OnceValue(func() string {
	info, _ := debug.ReadBuildInfo()
	return userAgent(info, reflect.TypeFor[Client]().PkgPath())
})

// userAgent names the module that holds pkg, with its version unless it is a
// development build.
func userAgent(info *debug.BuildInfo, pkg string) string {
	if info == nil {
		return userAgentProduct
	}

	var mod *debug.Module
	for _, m := range append([]*debug.Module{&info.Main}, info.Deps...) {
		if (pkg == m.Path || strings.HasPrefix(pkg, m.Path+"/")) && (mod == nil || len(m.Path) > len(mod.Path)) {
			mod = m
		}
	}
	if mod == nil {
		return userAgentProduct
	}
	if mod.Replace != nil {
		mod = mod.Replace
	}
	if mod.Version == "" || mod.Version == "(devel)" {
		return userAgentProduct
	}

	return userAgentProduct + "/" + mod.Version
}

// redact hides the credentials header sent, so a server that echoes them
// cannot leak them into an Error.
func redact(body []byte, header http.Header, cfg config) []byte {
	for _, cred := range cfg.credentials {
		value := header.Get(cred.header)
		_, token, _ := strings.Cut(value, " ")
		for _, secret := range []string{value, token} {
			if secret != "" {
				body = bytes.ReplaceAll(body, []byte(secret), []byte("[redacted]"))
			}
		}
	}

	return body
}

// retryable reports whether a failed request can be sent again.
func retryable(req *http.Request, resp *http.Response, err error, apiErr *Error) bool {
	if req.Body != nil && req.Body != http.NoBody && req.GetBody == nil {
		return false
	}

	idempotent := req.Method == http.MethodGet || req.Method == http.MethodHead ||
		req.Method == http.MethodPut || req.Method == http.MethodDelete
	switch {
	case err != nil:
		return idempotent && req.Context().Err() == nil
	case resp.StatusCode == http.StatusTooManyRequests || apiErr.Retryable:
		return true
	case resp.StatusCode >= 500 && resp.StatusCode != http.StatusNotImplemented:
		return idempotent
	}

	return false
}

// retryAfterBackOff prefers the server's Retry-After to the next backoff.
type retryAfterBackOff struct {
	backoff.BackOff
	after time.Duration
}

func (b *retryAfterBackOff) NextBackOff() time.Duration {
	after := b.after
	b.after = -1
	if after >= 0 {
		return after
	}

	return b.BackOff.NextBackOff()
}

// retryAfter returns the wait Retry-After asks for, at most a minute, or -1.
func retryAfter(resp *http.Response) time.Duration {
	if resp == nil {
		return -1
	}

	if seconds, err := strconv.Atoi(resp.Header.Get("Retry-After")); err == nil && seconds >= 0 {
		return min(time.Duration(seconds)*time.Second, time.Minute)
	}

	if at, err := http.ParseTime(resp.Header.Get("Retry-After")); err == nil {
		return min(max(time.Until(at), 0), time.Minute)
	}

	return -1
}

// decodeJSON decodes a JSON response body and closes it.
func decodeJSON[T any](resp *http.Response) (*T, error) {
	defer resp.Body.Close()

	mediaType, _, _ := mime.ParseMediaType(resp.Header.Get("Content-Type"))
	if mediaType != "" && mediaType != "application/json" &&
		!strings.HasSuffix(mediaType, "+json") {
		return nil, fmt.Errorf("sprites: expected a JSON response, got %s", mediaType)
	}

	value := new(T)
	if err := json.NewDecoder(resp.Body).Decode(value); err != nil {
		return nil, err
	}

	return value, nil
}

func isZero[T any](v T) bool {
	return reflect.ValueOf(&v).Elem().IsZero()
}

// discard drains and closes the response body.
func discard(resp *http.Response) error {
	defer resp.Body.Close()
	_, err := io.Copy(io.Discard, resp.Body)
	return err
}
