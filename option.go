package sprites

import (
	clientsignals "github.com/superfly/client-signals/go"
	"maps"
	"net/http"
	"strings"
	"time"
)

// defaultTimeout is how long one attempt at a request may take, unless the caller
// set a timeout. Creating a Sprite from a large image the platform hasn't pulled
// yet can take over two minutes.
const defaultTimeout = 5 * time.Minute

// An Option configures a Client, or a single request when passed to a method.
type Option func(*config)

type config struct {
	baseURL     string
	httpClient  *http.Client
	header      http.Header
	userAgent   string
	credentials map[string]credential
	maxRetries  int
	timeout     *time.Duration // nil unless WithTimeout set it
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

// WithHTTPClient sends requests with client instead of http.DefaultClient. A
// nil client means http.DefaultClient.
func WithHTTPClient(client *http.Client) Option {
	if client == nil {
		client = http.DefaultClient
	}
	return func(c *config) {
		c.httpClient = client
	}
}

// WithHeader sets a header on every request. Setting User-Agent is the same as
// WithUserAgent.
func WithHeader(key, value string) Option {
	return func(c *config) {
		if http.CanonicalHeaderKey(key) == "User-Agent" {
			c.userAgent = value
			return
		}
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

// WithTimeout sets how long each attempt at a request may take, including
// reading the response. It overrides the Timeout of the HTTP client, and 0 goes
// back to that Timeout, or to no limit if the client has none. Without this
// option, the limit is the HTTP client's Timeout if it has one, or else 5
// minutes. Creating a Sprite from a very large image can need more.
//
// A GET, PUT or DELETE that gets no response in time is retried, so it can take
// longer than this in total. Use the context to limit the total.
//
// This does not apply to streams and file uploads, but the HTTP client's Timeout
// does. Use the context to limit those instead.
func WithTimeout(d time.Duration) Option {
	return func(c *config) {
		c.timeout = &d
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
