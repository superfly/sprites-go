package sprites

import (
	clientsignals "github.com/superfly/client-signals/go"
	"maps"
	"net/http"
	"strings"
)

// An Option configures a Client, or a single request when passed to a method.
type Option func(*config)

type config struct {
	baseURL     string
	httpClient  *http.Client
	header      http.Header
	userAgent   string
	credentials map[string]credential
	maxRetries  int
	signals     *clientsignals.Signals
}

type credential struct {
	header string
	value  string
}

// WithBaseURL sends requests to baseURL instead of the default.
func WithBaseURL(baseURL string) Option {
	return func(c *config) {
		c.baseURL = strings.TrimRight(baseURL, "/")
	}
}

// WithHTTPClient sends requests with client instead of http.DefaultClient.
func WithHTTPClient(client *http.Client) Option {
	return func(c *config) {
		c.httpClient = client
	}
}

// WithHeader sets a header on every request.
func WithHeader(key, value string) Option {
	return func(c *config) {
		c.header.Set(key, value)
	}
}

// WithUserAgent names the caller in User-Agent, before this package's own
// product, as in "flyctl/1.2.3 sprites-go/v2.0.0".
func WithUserAgent(product string) Option {
	return func(c *config) {
		c.userAgent = product
	}
}

// WithClientSignals wraps the HTTP transport with sig.
func WithClientSignals(sig *clientsignals.Signals) Option {
	return func(c *config) {
		c.signals = sig
	}
}

// WithMaxRetries sets how many times a request is retried. The default is 2.
func WithMaxRetries(n int) Option {
	return func(c *config) {
		c.maxRetries = n
	}
}

func withCredential(scheme, header, value string) Option {
	return func(c *config) {
		c.credentials[scheme] = credential{header: header, value: value}
	}
}

func newConfig(baseURL string, opts []Option) config {
	c := config{
		baseURL:     baseURL,
		httpClient:  http.DefaultClient,
		header:      http.Header{},
		credentials: map[string]credential{},
		maxRetries:  2,
	}

	return c.with(opts)
}

func (c config) with(opts []Option) config {
	if len(opts) == 0 {
		return c
	}

	next := c
	next.header = c.header.Clone()
	next.credentials = make(map[string]credential, len(c.credentials))
	maps.Copy(next.credentials, c.credentials)
	for _, opt := range opts {
		opt(&next)
	}

	return next
}

// client returns the HTTP client to use, without modifying the caller's.
func (c config) client() *http.Client {
	if c.signals == nil {
		return c.httpClient
	}

	client := *c.httpClient
	transport := client.Transport
	if transport == nil {
		transport = http.DefaultTransport
	}
	client.Transport = c.signals.WrapTransport(transport)

	return &client
}
