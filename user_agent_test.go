package sprites

import (
	"context"
	"net/http"
	"net/http/httptest"
	"runtime/debug"
	"slices"
	"testing"

	clientsignals "github.com/superfly/client-signals/go"
)

// sentUserAgents makes an API call and an exec dial with opts, and returns the
// User-Agent values the server received for each.
func sentUserAgents(t *testing.T, opts ...Option) map[string][]string {
	t.Helper()

	got := make(chan []string, 1)
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		got <- r.Header.Values("User-Agent")
		w.WriteHeader(http.StatusBadRequest)
	}))
	t.Cleanup(srv.Close)

	client := NewClient(append([]Option{WithBaseURL(srv.URL)}, opts...)...)
	sent := map[string][]string{}
	for name, call := range map[string]func() error{
		"http": func() error {
			_, err := client.Sprites.Get(context.Background(), "box")
			return err
		},
		"exec": func() error {
			return client.Sprites.Exec.Command("box", "true").Start(context.Background())
		},
	} {
		err := call()
		select {
		case sent[name] = <-got:
		default:
			t.Fatalf("%s: no request reached the server: %v", name, err)
		}
	}
	return sent
}

func TestUserAgent(t *testing.T) {
	sdk := sdkUserAgent()
	signals := WithClientSignals(&clientsignals.Signals{Interactive: true, Parent: "zsh"})

	for _, tc := range []struct {
		name string
		opts []Option
		want string
	}{
		{"SDK only", nil, sdk},
		{"empty caller", []Option{WithUserAgent("")}, sdk},
		{"caller", []Option{WithUserAgent("flyctl/1.2.3")}, "flyctl/1.2.3 " + sdk},
		{
			"several caller products",
			[]Option{WithUserAgent("plugin/4.5 flyctl/1.2.3")},
			"plugin/4.5 flyctl/1.2.3 " + sdk,
		},
		{"client signals", []Option{signals}, sdk + " (interactive=true; parent=zsh)"},
		{
			"caller and client signals",
			[]Option{signals, WithUserAgent("flyctl/1.2.3")},
			"flyctl/1.2.3 " + sdk + " (interactive=true; parent=zsh)",
		},
	} {
		t.Run(tc.name, func(t *testing.T) {
			for path, got := range sentUserAgents(t, tc.opts...) {
				if !slices.Equal(got, []string{tc.want}) {
					t.Errorf("%s: User-Agent = %q, want %q", path, got, tc.want)
				}
			}
		})
	}
}

func TestUserAgentVersion(t *testing.T) {
	const path = "github.com/superfly/sprites-go/v2"
	app := debug.Module{Path: "example.com/app", Version: "v9.9.9"}
	v1 := &debug.Module{Path: "github.com/superfly/sprites-go", Version: "v0.3.4"}

	for _, tc := range []struct {
		name string
		info *debug.BuildInfo
		want string
	}{
		{"no build info", nil, "sprites-go"},
		{"not linked in", &debug.BuildInfo{Main: app}, "sprites-go"},
		{
			"dependency",
			&debug.BuildInfo{Main: app, Deps: []*debug.Module{{Path: path, Version: "v2.0.1"}}},
			"sprites-go/v2.0.1",
		},
		{
			"next to version 1",
			&debug.BuildInfo{Main: app, Deps: []*debug.Module{v1, {Path: path, Version: "v2.0.1"}}},
			"sprites-go/v2.0.1",
		},
		{
			"replaced by another version",
			&debug.BuildInfo{Main: app, Deps: []*debug.Module{{
				Path: path, Version: "v2.0.1",
				Replace: &debug.Module{Path: "example.com/fork", Version: "v2.0.2-fork"},
			}}},
			"sprites-go/v2.0.2-fork",
		},
		{
			"replaced by a local directory",
			&debug.BuildInfo{Main: app, Deps: []*debug.Module{{
				Path: path, Version: "v2.0.1", Replace: &debug.Module{Path: "../sprites-go"},
			}}},
			"sprites-go",
		},
		{
			"development build",
			&debug.BuildInfo{Main: debug.Module{Path: path, Version: "(devel)"}},
			"sprites-go",
		},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if got := userAgent(tc.info, path); got != tc.want {
				t.Errorf("userAgent = %q, want %q", got, tc.want)
			}
		})
	}
}
