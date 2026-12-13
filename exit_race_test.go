package sprites

import (
	"context"
	"io"
	"net/http"
	"net/http/httptest"
	"strings"
	"testing"

	"github.com/gorilla/websocket"
)

// TestExitCodeAfterCancelledWait checks ExitCode when Wait returned because
// the context was cancelled, which can happen before or after runIO records
// the exit. Run it with -race: ExitCode must not race with runIO, and must
// report either no exit (-1) or the real code, never a made-up 0.
func TestExitCodeAfterCancelledWait(t *testing.T) {
	// The server reports exit code 7 as soon as the command connects.
	server := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		conn, err := (&websocket.Upgrader{}).Upgrade(w, r, nil)
		if err != nil {
			return
		}
		defer conn.Close()

		_ = conn.WriteMessage(websocket.BinaryMessage, []byte{byte(StreamExit), 7})
		_, _, _ = conn.ReadMessage()
	}))
	defer server.Close()

	url := "ws" + strings.TrimPrefix(server.URL, "http")

	for range 50 {
		ctx, cancel := context.WithCancel(context.Background())

		req, err := http.NewRequest(http.MethodGet, url, nil)
		if err != nil {
			t.Fatal(err)
		}

		cmd := newWSCmdContext(ctx, req, "true")
		cmd.Stdout, cmd.Stderr = io.Discard, io.Discard

		if err := cmd.Start(); err != nil {
			cancel()
			t.Fatal(err)
		}

		cancel()
		_ = cmd.Wait()

		if code := cmd.ExitCode(); code != -1 && code != 7 {
			t.Fatalf("ExitCode after a cancelled Wait = %d, want -1 or 7", code)
		}

		<-cmd.doneChan

		if code := cmd.ExitCode(); code != -1 && code != 7 {
			t.Fatalf("ExitCode once the command is done = %d, want -1 or 7", code)
		}
	}
}
