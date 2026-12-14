package sprites

import (
	"context"
	"net/http"
	"net/http/httptest"
	"sync/atomic"
	"testing"
	"time"

	"github.com/gorilla/websocket"
)

// A sprite that refuses control connections is not asked again, while one that
// has not answered yet, as when it is still starting, is.
func TestControlProbe(t *testing.T) {
	tests := []struct {
		name string
		// first answers the first probe. Every later one is accepted.
		first       func(w http.ResponseWriter)
		wantProbes  int32
		wantControl bool
	}{
		{
			name: "not found",
			first: func(w http.ResponseWriter) {
				http.Error(w, "not found", http.StatusNotFound)
			},
			wantProbes:  1,
			wantControl: false,
		},
		{
			name: "unavailable",
			first: func(w http.ResponseWriter) {
				http.Error(w, "starting", http.StatusServiceUnavailable)
			},
			wantProbes:  2,
			wantControl: true,
		},
		{
			name: "no answer",
			first: func(http.ResponseWriter) {
				time.Sleep(300 * time.Millisecond)
			},
			wantProbes:  2,
			wantControl: true,
		},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			client, probes := newControlServer(t, func(n int32, w http.ResponseWriter, _ *http.Request) bool {
				if n > 1 {
					return false
				}
				tt.first(w)

				return true
			})

			sprite := client.Sprite("test")
			sprite.ensureControlSupport(context.Background())

			if got := probes.Load(); got != tt.wantProbes {
				t.Errorf("probes = %d, want %d", got, tt.wantProbes)
			}
			if sprite.supportsControl != tt.wantControl {
				t.Errorf("supportsControl = %v, want %v", sprite.supportsControl, tt.wantControl)
			}
		})
	}
}

// Asking again gives up as soon as the first probe did, so a sprite that is
// still starting does not hold up each command that asks.
func TestControlProbeGivesUp(t *testing.T) {
	client, probes := newControlServer(t, func(_ int32, _ http.ResponseWriter, r *http.Request) bool {
		hang(r)

		return true
	})

	sprite := client.Sprite("test")

	start := time.Now()
	sprite.ensureControlSupport(context.Background())

	if elapsed := time.Since(start); elapsed > time.Second {
		t.Errorf("asking again took %v, want about the 100ms probe timeout", elapsed)
	}
	if got := probes.Load(); got != 2 {
		t.Errorf("probes = %d, want 2", got)
	}
}

// While one command asks, others sharing the Sprite use direct connections
// rather than asking too.
func TestControlProbeOneAtATime(t *testing.T) {
	arrived := make(chan struct{})
	release := make(chan struct{})

	client, probes := newControlServer(t, func(n int32, w http.ResponseWriter, _ *http.Request) bool {
		switch n {
		case 1:
			http.Error(w, "starting", http.StatusServiceUnavailable)
			return true
		case 2:
			close(arrived)
			<-release
		}

		return false
	}, WithControlInitTimeout(5*time.Second))

	sprite := client.Sprite("test")

	asked := make(chan bool)
	go func() {
		asked <- sprite.ensureControlSupport(context.Background())
	}()
	<-arrived

	for range 3 {
		if sprite.ensureControlSupport(context.Background()) {
			t.Error("asking during a probe: got control, want a direct connection")
		}
	}
	close(release)

	if !<-asked {
		t.Error("probe: got no control, want control")
	}
	if got := probes.Load(); got != 2 {
		t.Errorf("probes = %d, want 2", got)
	}
}

// A probe's connection counts against the pool's cap like any other.
func TestControlProbePoolCap(t *testing.T) {
	client, probes := newControlServer(t, func(n int32, w http.ResponseWriter, _ *http.Request) bool {
		if n > 1 {
			return false
		}
		http.Error(w, "starting", http.StatusServiceUnavailable)

		return true
	})

	sprite := client.Sprite("test")

	pool := client.getOrCreatePool("test")
	pool.mu.Lock()
	for range maxPoolSize {
		pool.conns = append(pool.conns, &controlConn{
			busy:     true,
			cancel:   func() {},
			closedCh: make(chan struct{}),
		})
	}
	pool.mu.Unlock()

	if sprite.ensureControlSupport(context.Background()) {
		t.Error("asking with a full pool: got control, want a direct connection")
	}
	if got := probes.Load(); got != 1 {
		t.Errorf("probes = %d, want 1", got)
	}

	pool.mu.Lock()
	defer pool.mu.Unlock()
	if got := len(pool.conns); got != maxPoolSize {
		t.Errorf("pool size = %d, want %d", got, maxPoolSize)
	}
}

// newControlServer serves control connections for the sprite "test" to the
// returned client, which opts configure further. refuse may answer a probe
// instead, and says so by returning true; n counts probes from 1.
func newControlServer(t *testing.T, refuse func(n int32, w http.ResponseWriter, r *http.Request) bool, opts ...Option) (*Client, *atomic.Int32) {
	t.Helper()

	var probes atomic.Int32

	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.URL.Path != "/v1/sprites/test/control" {
			http.NotFound(w, r)
			return
		}
		if refuse(probes.Add(1), w, r) {
			return
		}

		conn, err := (&websocket.Upgrader{}).Upgrade(w, r, nil)
		if err != nil {
			return
		}
		defer conn.Close()

		// Stay until the client is done with the connection.
		for {
			if _, _, err := conn.ReadMessage(); err != nil {
				return
			}
		}
	}))
	t.Cleanup(srv.Close)

	opts = append([]Option{WithBaseURL(srv.URL), WithControlInitTimeout(100 * time.Millisecond)}, opts...)
	client := New("test-token", opts...)
	t.Cleanup(func() { client.Close() })

	return client, &probes
}

// hang answers nothing until the client gives up.
func hang(r *http.Request) {
	select {
	case <-r.Context().Done():
	case <-time.After(5 * time.Second):
	}
}
