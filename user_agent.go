package sprites

import "net/http"

// defaultWebSocketUserAgent is the User-Agent the proxy and control
// WebSocket dials send when WithUserAgent is unset. Plain HTTP requests and
// exec dials send no User-Agent of their own by default, so net/http fills in
// Go's default.
const defaultWebSocketUserAgent = "sprites-go-sdk/1.0"

// WithUserAgent sets the User-Agent header on every outgoing request the
// Client makes: plain HTTP calls and the WebSocket dials used for
// exec/proxy/control connections. The value replaces the SDK's default
// rather than being appended to it. With WithClientSignals, plain HTTP
// requests still get the client-signals token appended to this value.
//
// The header is set before a request reaches the http.Client's Transport,
// so a Transport supplied through WithHTTPClient that sets User-Agent itself
// has the last word on plain HTTP calls. WebSocket dials never go through
// that Transport and always carry this value.
//
// Disabled by default; an empty ua is a no-op.
func WithUserAgent(ua string) Option {
	return func(c *Client) {
		c.userAgent = ua
	}
}

// applyUserAgent sets User-Agent on a WebSocket dial's header to ua, or to
// fallback when ua is empty. When both are empty the header is left alone.
func applyUserAgent(header http.Header, ua, fallback string) {
	if ua == "" {
		ua = fallback
	}
	if ua == "" {
		return
	}
	header.Set("User-Agent", ua)
}

// userAgentTransport wraps an http.RoundTripper to set User-Agent on every
// request it forwards.
type userAgentTransport struct {
	wrapped http.RoundTripper
	ua      string
}

// RoundTrip clones req, sets User-Agent on the clone, and forwards it.
func (t *userAgentTransport) RoundTrip(req *http.Request) (*http.Response, error) {
	req = req.Clone(req.Context())
	req.Header.Set("User-Agent", t.ua)

	return t.wrapped.RoundTrip(req)
}
