package sprites

import (
	"context"
	"net/http"
	"net/http/httptest"
	"os"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/gorilla/websocket"
)

func TestWSCmdCloseDoesNotRaceWriteLoop(t *testing.T) {
	upgrader := websocket.Upgrader{
		CheckOrigin: func(*http.Request) bool { return true },
	}

	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		conn, err := upgrader.Upgrade(w, r, nil)
		if err != nil {
			return
		}
		defer conn.Close()

		// Keep reading until client closes, then send exit frame after a short delay
		go func() {
			for {
				if _, _, err := conn.ReadMessage(); err != nil {
					return
				}
			}
		}()

		time.Sleep(15 * time.Millisecond)
		_ = conn.WriteMessage(websocket.TextMessage, []byte(`{"type":"exit","exit_code":0}`))
	}))
	defer srv.Close()

	wsURL := "ws" + strings.TrimPrefix(srv.URL, "http") + "/exec"
	req, err := http.NewRequestWithContext(context.Background(), http.MethodGet, wsURL, nil)
	if err != nil {
		t.Fatalf("new request: %v", err)
	}

	cmd := newWSCmd(req, "echo", "hi")
	cmd.Stdin = strings.NewReader(strings.Repeat("hello world\n", 1024))

	if err := cmd.Start(); err != nil {
		t.Fatalf("start: %v", err)
	}

	// Concurrently write and close to exercise writeLoop vs wsCmd.Close
	var wg sync.WaitGroup
	wg.Add(1)
	go func() {
		defer wg.Done()
		for i := 0; i < 50; i++ {
			if cmd.adapter != nil {
				_ = cmd.adapter.WriteStream(StreamStdin, []byte("ping"))
			}
		}
	}()

	time.Sleep(5 * time.Millisecond)
	_ = cmd.Close()
	wg.Wait()
	_ = cmd.Wait()
}

func TestTTYResizeDoesNotReadStdinAfterCommandReturns(t *testing.T) {
	upgrader := websocket.Upgrader{
		CheckOrigin: func(*http.Request) bool { return true },
	}

	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		conn, err := upgrader.Upgrade(w, r, nil)
		if err != nil {
			return
		}
		defer conn.Close()

		// Delay exit past the 10ms TTY resize timer so the resize goroutine reaches the fd check
		time.Sleep(40 * time.Millisecond)
		_ = conn.WriteMessage(websocket.TextMessage, []byte(`{"type":"exit","exit_code":0}`))
	}))
	defer srv.Close()

	origStdin := os.Stdin
	r, w, err := os.Pipe()
	if err != nil {
		t.Fatalf("os.Pipe: %v", err)
	}
	os.Stdin = r
	t.Cleanup(func() {
		os.Stdin = origStdin
		_ = r.Close()
		_ = w.Close()
	})

	wsURL := "ws" + strings.TrimPrefix(srv.URL, "http") + "/exec"
	req, err := http.NewRequestWithContext(context.Background(), http.MethodGet, wsURL, nil)
	if err != nil {
		t.Fatalf("new request: %v", err)
	}

	cmd := newWSCmd(req, "bash")
	cmd.Tty = true

	if err := cmd.Start(); err != nil {
		t.Fatalf("start: %v", err)
	}

	// Simulate caller restoring/closing os.Stdin immediately after Start returns
	os.Stdin = origStdin
	_ = r.Close()
	_ = w.Close()

	if err := cmd.Wait(); err != nil {
		t.Fatalf("wait: %v", err)
	}
}

func TestProxyConnCloseDoesNotRaceWrite(t *testing.T) {
	upgrader := websocket.Upgrader{
		CheckOrigin: func(*http.Request) bool { return true },
	}

	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		conn, err := upgrader.Upgrade(w, r, nil)
		if err != nil {
			return
		}
		defer conn.Close()

		for {
			if _, _, err := conn.ReadMessage(); err != nil {
				return
			}
		}
	}))
	defer srv.Close()

	wsURL := "ws" + strings.TrimPrefix(srv.URL, "http")
	wsConn, _, err := websocket.DefaultDialer.Dial(wsURL, nil)
	if err != nil {
		t.Fatalf("dial: %v", err)
	}

	pConn := &proxyConn{
		conn:       wsConn,
		remoteAddr: &proxyAddr{network: "tcp", address: "127.0.0.1:80"},
	}

	stop := make(chan struct{})
	var wg sync.WaitGroup
	wg.Add(1)
	go func() {
		defer wg.Done()
		payload := make([]byte, 1024)
		for {
			select {
			case <-stop:
				return
			default:
				if _, err := pConn.Write(payload); err != nil {
					return
				}
			}
		}
	}()

	time.Sleep(5 * time.Millisecond)
	_ = pConn.Close()
	close(stop)
	wg.Wait()
}
