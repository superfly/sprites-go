package sprites

import (
	"context"
	"net/http"
	"net/http/httptest"
	"slices"
	"strings"
	"sync"
	"testing"

	clientsignals "github.com/superfly/client-signals/go"
)

// goDefaultUserAgent is what net/http writes when a request has no
// User-Agent of its own.
const goDefaultUserAgent = "Go-http-client/1.1"

// uaRecorder is an httptest server that records the User-Agent of the last
// request it saw and rejects every request, so dials fail after the
// handshake request has been sent.
type uaRecorder struct {
	*httptest.Server
	mu sync.Mutex
	ua []string
}

// newUARecorder starts a uaRecorder; it is closed when t ends.
func newUARecorder(t *testing.T) *uaRecorder {
	t.Helper()
	r := &uaRecorder{}
	r.Server = httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, req *http.Request) {
		r.mu.Lock()
		r.ua = req.Header.Values("User-Agent")
		r.mu.Unlock()
		w.WriteHeader(http.StatusServiceUnavailable)
	}))
	t.Cleanup(r.Close)

	return r
}

// last returns the User-Agent values of the most recent request and forgets
// them, so a call that never reaches the server reads as nil.
func (r *uaRecorder) last() []string {
	r.mu.Lock()
	defer r.mu.Unlock()
	ua := r.ua
	r.ua = nil

	return ua
}

// uaPaths are the four ways a Client reaches the server: a plain HTTP call
// and the exec, proxy and control WebSocket dials. Each call is expected to
// fail against uaRecorder; only the request it sent matters.
var uaPaths = []struct {
	name string
	call func(c *Client)
}{
	{"http", func(c *Client) { _, _ = c.GetSprite(context.Background(), "test") }},
	{"exec", func(c *Client) { _ = c.Sprite("test").Command("true").Start() }},
	{"proxy", func(c *Client) { _, _ = c.ProxySocket(context.Background(), "tcp", "test", "localhost:8080") }},
	{"control", func(c *Client) { _, _ = c.getOrCreatePool("test").dial(context.Background()) }},
}

func TestUserAgent(t *testing.T) {
	defaults := map[string]string{
		"http":    goDefaultUserAgent,
		"exec":    goDefaultUserAgent,
		"proxy":   defaultWebSocketUserAgent,
		"control": defaultWebSocketUserAgent,
	}

	for _, p := range uaPaths {
		t.Run(p.name, func(t *testing.T) {
			srv := newUARecorder(t)

			p.call(New("test-token", WithBaseURL(srv.URL), WithDisableControl()))
			if got, want := srv.last(), []string{defaults[p.name]}; !slices.Equal(got, want) {
				t.Errorf("without option: User-Agent = %q, want %q", got, want)
			}

			p.call(New("test-token", WithBaseURL(srv.URL), WithDisableControl(), WithUserAgent("flyctl/1.2.3")))
			if got, want := srv.last(), []string{"flyctl/1.2.3"}; !slices.Equal(got, want) {
				t.Errorf("with option: User-Agent = %q, want %q", got, want)
			}

			p.call(New("test-token", WithBaseURL(srv.URL), WithDisableControl(), WithUserAgent("")))
			if got, want := srv.last(), []string{defaults[p.name]}; !slices.Equal(got, want) {
				t.Errorf("with empty option: User-Agent = %q, want %q", got, want)
			}
		})
	}
}

// uaSettingTransport stands in for a caller's transport that sets its own
// User-Agent, as flyctl's does.
type uaSettingTransport struct{ ua string }

// RoundTrip sets User-Agent on a clone of req and sends it with the default
// transport.
func (t uaSettingTransport) RoundTrip(req *http.Request) (*http.Response, error) {
	req = req.Clone(req.Context())
	req.Header.Set("User-Agent", t.ua)

	return http.DefaultTransport.RoundTrip(req)
}

func TestUserAgent_CallerTransportWinsOnHTTPOnly(t *testing.T) {
	httpClient := &http.Client{Transport: uaSettingTransport{ua: "caller-transport/1"}}

	for _, p := range uaPaths {
		t.Run(p.name, func(t *testing.T) {
			srv := newUARecorder(t)
			p.call(New("test-token",
				WithBaseURL(srv.URL),
				WithDisableControl(),
				WithHTTPClient(httpClient),
				WithUserAgent("flyctl/1.2.3"),
			))

			want := "flyctl/1.2.3"
			if p.name == "http" {
				want = "caller-transport/1"
			}
			if got := srv.last(); !slices.Equal(got, []string{want}) {
				t.Errorf("User-Agent = %q, want %q", got, want)
			}
		})
	}
}

func TestUserAgent_ClientSignalsAppendsOnHTTP(t *testing.T) {
	srv := newUARecorder(t)
	sig := &clientsignals.Signals{Interactive: true, Parent: "test"}

	c := New("test-token", WithBaseURL(srv.URL), WithUserAgent("flyctl/1.2.3"), WithClientSignals(sig))
	_, _ = c.GetSprite(context.Background(), "test")

	got := srv.last()
	if len(got) != 1 || !strings.HasPrefix(got[0], "flyctl/1.2.3 ") {
		t.Errorf("User-Agent = %q, want %q followed by the client-signals token", got, "flyctl/1.2.3")
	}
}
