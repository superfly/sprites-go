package sprites_test

import (
	"context"
	"encoding/json"
	"errors"
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"os"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/coder/websocket"
	sprites "github.com/superfly/sprites-go/v2"
)

// relayAPI is a fake API that serves exec sessions and their Kill endpoint.
type relayAPI struct {
	client *sprites.Client

	// delay is how long a session takes to send session_info.
	delay time.Duration

	mu       sync.Mutex
	commands [][]string
	kills    []string
	killed   chan struct{}
}

// newRelayAPI serves sessions on "box" with handle. Every session is "s1".
func newRelayAPI(t *testing.T, handle func(*session)) *relayAPI {
	t.Helper()

	api := &relayAPI{killed: make(chan struct{})}
	mux := http.NewServeMux()
	mux.HandleFunc("GET /sprites/box/exec", func(w http.ResponseWriter, r *http.Request) {
		api.mu.Lock()
		api.commands = append(api.commands, r.URL.Query()["cmd"])
		api.mu.Unlock()

		conn, err := websocket.Accept(w, r, nil)
		if err != nil {
			t.Error(err)
			return
		}
		defer conn.CloseNow()
		s := &session{t: t, conn: conn}
		time.Sleep(api.delay)
		s.info("s1", false)
		handle(s)
	})
	mux.HandleFunc("POST /sprites/box/exec/{id}/kill", func(w http.ResponseWriter, r *http.Request) {
		var body struct{ Signal string }
		json.NewDecoder(r.Body).Decode(&body)
		api.mu.Lock()
		api.kills = append(api.kills, r.PathValue("id")+" "+body.Signal)
		if len(api.kills) == 1 {
			close(api.killed)
		}
		api.mu.Unlock()
		w.Header().Set("Content-Type", "application/json")
		io.WriteString(w, `{}`)
	})
	srv := httptest.NewServer(mux)
	t.Cleanup(srv.Close)
	api.client = sprites.NewClient(sprites.WithBaseURL(srv.URL), sprites.WithToken("tok"))

	return api
}

// requests returns the commands run and the kills sent so far.
func (a *relayAPI) requests() ([][]string, []string) {
	a.mu.Lock()
	defer a.mu.Unlock()
	return slices.Clone(a.commands), slices.Clone(a.kills)
}

// dialBox dials addr in "box", and closes the connection when the test ends.
func dialBox(t *testing.T, client *sprites.Client, addr string) net.Conn {
	t.Helper()

	conn, err := client.Sprites.Exec.Dial(t.Context(), "box", addr)
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { conn.Close() })

	return conn
}

func TestDialPassesTheAddressAsArguments(t *testing.T) {
	t.Parallel()
	api := newRelayAPI(t, func(s *session) {
		s.frame(frameStdout, ".hello")
		s.exit(0)
	})

	for addr, want := range map[string][]string{
		":80":           {"localhost", "80"},
		"[::1]:80":      {"::1", "80"},
		"$(reboot):a;b": {"$(reboot)", "a;b"},
	} {
		conn := dialBox(t, api.client, addr)
		if got, err := io.ReadAll(conn); err != nil || string(got) != "hello" {
			t.Fatalf("read %q, %v", got, err)
		}
		if conn.RemoteAddr().String() != net.JoinHostPort(want[0], want[1]) {
			t.Errorf("RemoteAddr = %v", conn.RemoteAddr())
		}

		commands, _ := api.requests()
		args := commands[len(commands)-1]
		if len(args) != 6 || !slices.Equal(args[4:], want) {
			t.Fatalf("command = %q", args)
		}
		if strings.Contains(args[2], "reboot") {
			t.Error("the address is in the script")
		}
	}
}

func TestDialFailures(t *testing.T) {
	t.Parallel()
	api := newRelayAPI(t, func(s *session) {
		s.conn.Close(websocket.StatusInternalError, "no_room")
	})

	_, err := api.client.Sprites.Exec.Dial(t.Context(), "box", "no port")
	if addrErr := (*net.AddrError)(nil); !errors.As(err, &addrErr) {
		t.Errorf("bad address: %v", err)
	}
	_, err = api.client.Sprites.Exec.Dial(t.Context(), "missing", ":80")
	if !errors.Is(err, sprites.ErrNotFound) {
		t.Errorf("missing sprite: %v", err)
	}
	_, err = api.client.Sprites.Exec.Dial(t.Context(), "box", ":80")
	if execErr := (*sprites.ExecError)(nil); !errors.As(err, &execErr) || !strings.Contains(err.Error(), "no_room") {
		t.Errorf("failed session: %v", err)
	}
}

func TestDialContextOnlyBoundsConnecting(t *testing.T) {
	t.Parallel()
	var api *relayAPI
	api = newRelayAPI(t, func(s *session) {
		commands, _ := api.requests()
		if commands[len(commands)-1][5] == "1" {
			<-api.killed
			s.exit(137)
			return
		}
		s.frame(frameStdout, ".")
		_, data := s.recv()
		s.frame(frameStdout, string(data))
		s.exit(3)
	})

	api.delay = 100 * time.Millisecond

	ctx, cancel := context.WithCancel(t.Context())
	conn, err := api.client.Sprites.Exec.Dial(ctx, "box", ":2")
	if err != nil {
		t.Fatal(err)
	}
	cancel()
	if _, err := conn.Write([]byte("hi")); err != nil {
		t.Fatal(err)
	}
	if got, err := io.ReadAll(conn); err != nil || string(got) != "\x000 2\nhi" {
		t.Fatalf("read %q, %v", got, err)
	}

	// This gives up before the session ID arrives.
	ctx, cancel = context.WithTimeout(t.Context(), 50*time.Millisecond)
	defer cancel()
	if _, err := api.client.Sprites.Exec.Dial(ctx, "box", ":1"); err != context.DeadlineExceeded {
		t.Fatalf("err = %v", err)
	}
	select {
	case <-api.killed:
	case <-time.After(5 * time.Second):
		t.Fatal("the abandoned command was not killed")
	}
}

func TestDialConnFailsWhenTheSessionDrops(t *testing.T) {
	t.Parallel()
	api := newRelayAPI(t, func(s *session) {
		s.frame(frameStdout, ".partial")
		s.conn.Close(websocket.StatusServiceRestart, "server_restarting")
	})

	conn := dialBox(t, api.client, ":80")
	got, err := io.ReadAll(conn)
	execErr := (*sprites.ExecError)(nil)
	if string(got) != "partial" || !errors.As(err, &execErr) {
		t.Fatalf("read %q, %v", got, err)
	}
	if _, err := conn.Write([]byte("x")); !errors.As(err, &execErr) {
		t.Errorf("write after the drop: %v", err)
	}
	for range 2 {
		if err := conn.Close(); !errors.As(err, &execErr) {
			t.Errorf("close: %v", err)
		}
	}

	commands, kills := api.requests()
	if len(commands) != 1 {
		t.Errorf("%d exec requests; the session must not reattach", len(commands))
	}
	if !slices.Equal(kills, []string{"s1 KILL"}) {
		t.Errorf("kills = %q", kills)
	}
}

func TestDialConnTellsAFailureFromAClose(t *testing.T) {
	t.Parallel()
	var message string
	api := newRelayAPI(t, func(s *session) {
		s.frame(frameStdout, ".partial")
		s.frame(frameStderr, message)
		s.exit(3)
	})

	for _, message = range []string{"", "dd: IO error: Broken pipe", "dd: IO error: Timed out"} {
		conn := dialBox(t, api.client, ":80")
		got, err := io.ReadAll(conn)
		failed := strings.Contains(message, "Timed out")
		if string(got) != "partial" || (err != nil) != failed {
			t.Errorf("%q: read %q, %v", message, got, err)
		}
		if err := conn.Close(); (err != nil) != failed {
			t.Errorf("%q: Close returned %v", message, err)
		}
	}
}

func TestDialConnCloseKillsACommandThatStays(t *testing.T) {
	t.Parallel()
	var api *relayAPI
	api = newRelayAPI(t, func(s *session) {
		s.frame(frameStdout, ".")
		<-api.killed
		s.exit(137)
	})

	conn := dialBox(t, api.client, ":80")
	start := time.Now()
	if err := conn.Close(); err == nil {
		t.Error("Close did not report the kill")
	}
	if took := time.Since(start); took > 8*time.Second {
		t.Errorf("Close took %v", took)
	}
	if _, kills := api.requests(); !slices.Equal(kills, []string{"s1 KILL"}) {
		t.Errorf("kills = %q", kills)
	}
}

func TestDialConnCloseReportsUnconfirmedData(t *testing.T) {
	t.Parallel()
	confirm := make(chan bool, 2)
	api := newRelayAPI(t, func(s *session) {
		s.frame(frameStdout, ".")
		s.recv()
		if <-confirm {
			s.frame(frameStderr, "\x00")
		}
		s.stdin()
		s.exit(0)
	})

	for _, confirmed := range []bool{true, false} {
		conn := dialBox(t, api.client, ":80")
		if _, err := conn.Write([]byte("data")); err != nil {
			t.Fatal(err)
		}
		confirm <- confirmed
		if err := conn.Close(); (err == nil) != confirmed {
			t.Errorf("confirmed %v: Close returned %v", confirmed, err)
		}
	}
}

func TestDialConnWriteWaitsForTheWindow(t *testing.T) {
	t.Parallel()
	deadline := make(chan struct{})
	received := make(chan int, 1)
	api := newRelayAPI(t, func(s *session) {
		s.frame(frameStdout, ".")
		<-deadline
		total := 0
		for {
			_, data := s.recv()
			if len(data) == 0 || data[0] == frameStdinEOF {
				break
			}
			total += len(data) - 1
			s.frame(frameStderr, "\x00")
		}
		received <- total
		s.exit(0)
	})

	conn := dialBox(t, api.client, ":80")
	conn.SetWriteDeadline(time.Now().Add(300 * time.Millisecond))
	n, err := conn.Write(make([]byte, 1<<20))
	if !errors.Is(err, os.ErrDeadlineExceeded) || n < 90<<10 || n > 128<<10 {
		t.Fatalf("wrote %d, %v", n, err)
	}

	// Acknowledgements make room again.
	close(deadline)
	conn.SetWriteDeadline(time.Time{})
	if _, err := conn.Write(make([]byte, 1<<20)); err != nil {
		t.Fatal(err)
	}
	if err := conn.Close(); err != nil {
		t.Error(err)
	}
	if total := <-received; total < n+1<<20 {
		t.Errorf("received %d bytes of %d", total, n+1<<20)
	}
}
