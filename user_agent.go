package sprites

import (
	"net/http"
	"runtime/debug"
	"sync"
)

// sdkModulePath is this module's import path, used to find its version in
// the running binary's build info.
const sdkModulePath = "github.com/superfly/sprites-go"

// sdkProduct is the product token the SDK names itself with in User-Agent.
const sdkProduct = "sprites-go"

// sdkUserAgent returns the SDK's own User-Agent product, "sprites-go/<version>",
// with the version read once from the binary's build info. It is plain
// "sprites-go" when no released version is recorded (tests, a local replace).
var sdkUserAgent = sync.OnceValue(func() string {
	info, _ := debug.ReadBuildInfo()
	return sdkUserAgentFrom(info)
})

// sdkUserAgentFrom builds the SDK's User-Agent product from build info:
// the version of this module as a dependency (or as the main module), or
// no version when info is nil or the version is "(devel)" or empty.
func sdkUserAgentFrom(info *debug.BuildInfo) string {
	if info == nil {
		return sdkProduct
	}

	mod := &info.Main
	for _, dep := range info.Deps {
		if dep.Path == sdkModulePath {
			mod = dep
			break
		}
	}
	if mod.Path != sdkModulePath {
		return sdkProduct
	}
	if mod.Replace != nil {
		mod = mod.Replace
	}
	if mod.Version == "" || mod.Version == "(devel)" {
		return sdkProduct
	}

	return sdkProduct + "/" + mod.Version
}

// composeUserAgent returns the User-Agent every request carries: the
// caller's product from WithUserAgent, if any, followed by the SDK's own,
// as RFC 9110 section 10.1.5 lists products in decreasing significance.
func composeUserAgent(callerUA string) string {
	if callerUA == "" {
		return sdkUserAgent()
	}

	return callerUA + " " + sdkUserAgent()
}

// WithUserAgent names the caller in the User-Agent header of every outgoing
// request the Client makes: plain HTTP calls and the WebSocket dials used for
// exec/proxy/control connections. The SDK's own product follows it, so a
// request carries for example "flyctl/1.2.3 sprites-go/v0.2.5". Without it,
// requests carry just the SDK's product. With WithClientSignals, plain HTTP
// requests also get the client-signals token appended.
//
// The header is set before a request reaches the http.Client's Transport,
// so a Transport supplied through WithHTTPClient that sets User-Agent itself
// has the last word on plain HTTP calls. WebSocket dials never go through
// that Transport and always carry this value.
//
// An empty ua is a no-op.
func WithUserAgent(ua string) Option {
	return func(c *Client) {
		c.userAgent = ua
	}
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
