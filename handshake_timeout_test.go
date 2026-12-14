package sprites

import (
	"context"
	"errors"
	"net"
	"net/http"
	"net/http/httptest"
	"testing"
	"time"

	"github.com/gorilla/websocket"
)

// A new command waits for its sprite to start, while an attach gives up early.
func TestHandshakeTimeout(t *testing.T) {
	oldStart, oldAttach := startHandshakeTimeout, attachHandshakeTimeout
	startHandshakeTimeout, attachHandshakeTimeout = 10*time.Second, 50*time.Millisecond
	t.Cleanup(func() { startHandshakeTimeout, attachHandshakeTimeout = oldStart, oldAttach })

	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		time.Sleep(300 * time.Millisecond)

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

	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	sprite := New("test-token", WithBaseURL(srv.URL), WithDisableControl()).Sprite("test")

	cmd := sprite.CommandContext(ctx, "true")
	cmd.SetTTY(true)

	if err := cmd.Start(); err != nil {
		t.Errorf("starting a command: error = %v", err)
	}

	err := sprite.AttachSessionContext(ctx, "1").Start()

	var netErr net.Error
	if !errors.As(err, &netErr) || !netErr.Timeout() {
		t.Errorf("attaching to a session: error = %v, want a timeout", err)
	}
}
