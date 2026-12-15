package sprites_test

import (
	"bytes"
	"context"
	"crypto/rand"
	"encoding/base64"
	"encoding/json"
	"errors"
	"io"
	"net/http"
	"net/http/httptest"
	"slices"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/coder/websocket"
	sprites "github.com/superfly/sprites-go/v2"
)

const (
	frameStdout   = 1
	frameStderr   = 2
	frameExit     = 3
	frameStdinEOF = 4
)

// session is the server side of one exec WebSocket connection.
type session struct {
	t    *testing.T
	conn *websocket.Conn
}

func (s *session) info(id string, tty bool) {
	data, _ := json.Marshal(map[string]any{"type": "session_info", "session_id": id, "tty": tty})
	s.send(websocket.MessageText, data)
}

func (s *session) send(typ websocket.MessageType, data []byte) {
	if err := s.conn.Write(context.Background(), typ, data); err != nil {
		s.t.Errorf("server write: %v", err)
	}
}

func (s *session) text(message string) {
	s.send(websocket.MessageText, []byte(message))
}

func (s *session) frame(stream byte, data string) {
	s.send(websocket.MessageBinary, append([]byte{stream}, data...))
}

func (s *session) exit(code byte) {
	s.frame(frameExit, string([]byte{code}))
}

func (s *session) recv() (websocket.MessageType, []byte) {
	typ, data, err := s.conn.Read(context.Background())
	if err != nil {
		s.t.Errorf("server read: %v", err)
	}
	return typ, data
}

// stdin reads stdin frames until EOF and returns their payload.
func (s *session) stdin() string {
	var in strings.Builder
	for {
		_, data := s.recv()
		if len(data) == 0 || data[0] == frameStdinEOF {
			return in.String()
		}
		in.Write(data[1:])
	}
}

// execServer serves exec WebSockets, calling handle once per connection. A
// sprite other than "box" gets a 404. The nth request has request ID "req-n".
func execServer(t *testing.T, handle func(*session)) (*sprites.Client, *[]*http.Request) {
	t.Helper()

	var mu sync.Mutex
	var requests []*http.Request
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		mu.Lock()
		requests = append(requests, r)
		w.Header().Set("X-Request-Id", "req-"+strconv.Itoa(len(requests)))
		mu.Unlock()

		if r.URL.Path != "/sprites/box/exec" {
			w.Header().Set("Content-Type", "application/json")
			w.WriteHeader(http.StatusNotFound)
			io.WriteString(w, `{"error": "not_found", "message": "no such sprite"}`)
			return
		}

		conn, err := websocket.Accept(w, r, nil)
		if err != nil {
			t.Error(err)
			return
		}
		defer conn.CloseNow()
		handle(&session{t: t, conn: conn})
	}))
	t.Cleanup(srv.Close)

	client := sprites.NewClient(sprites.WithBaseURL(srv.URL), sprites.WithToken("tok"))
	return client, &requests
}

func TestCommandOutput(t *testing.T) {
	client, requests := execServer(t, func(s *session) {
		s.info("s1", false)
		s.frame(frameStdout, s.stdin())
		s.frame(frameStderr, "ignored")
		s.exit(0)
	})

	cmd := client.Sprites.Exec.Command("box", "cat", "-")
	cmd.Env = []string{"A=1", "B=2"}
	cmd.Dir = "/app"
	cmd.Stdin = strings.NewReader("hello")
	var out strings.Builder
	cmd.Stdout = &out

	err := cmd.RunStreaming(context.Background())
	if err != nil || out.String() != "hello" {
		t.Fatalf("out = %q, err = %v", out.String(), err)
	}
	if cmd.SessionID() != "s1" {
		t.Fatalf("session = %q", cmd.SessionID())
	}

	r := (*requests)[0]
	q := r.URL.Query()
	if strings.Join(q["cmd"], " ") != "cat -" ||
		strings.Join(q["env"], ",") != "A=1,B=2" ||
		q.Get("dir") != "/app" ||
		q.Has("tty") {
		t.Fatalf("query = %v", q)
	}
	if r.Header.Get("Authorization") != "Bearer tok" ||
		r.Header.Get("Sprites-Api-Version") != sprites.APIVersion {
		t.Fatalf("header = %v", r.Header)
	}
}

func TestExitError(t *testing.T) {
	client, _ := execServer(t, func(s *session) {
		s.info("s1", false)
		s.stdin()
		s.frame(frameStderr, "boom")
		s.exit(3)
	})

	var stderr strings.Builder
	cmd := client.Sprites.Exec.Command("box", "false")
	cmd.Stderr = &stderr

	err := cmd.RunStreaming(context.Background())
	var exitErr *sprites.ExitError
	if !errors.As(err, &exitErr) || exitErr.ExitCode() != 3 || stderr.String() != "boom" {
		t.Fatalf("err = %#v, stderr = %q", err, stderr.String())
	}
}

func TestTTY(t *testing.T) {
	var got []string
	client, requests := execServer(t, func(s *session) {
		s.info("s1", true)
		for len(got) < 2 {
			typ, data := s.recv()
			got = append(got, typ.String()+":"+string(data))
		}
		s.send(websocket.MessageBinary, []byte("\x1b[1mok"))
		s.text(`{"type": "exit", "exit_code": 0}`)
	})

	stdin, stdinWriter := io.Pipe()
	var out strings.Builder
	cmd := client.Sprites.Exec.Command("box", "bash")
	cmd.TTY, cmd.Rows, cmd.Cols = true, 24, 80
	cmd.Stdin, cmd.Stdout = stdin, &out

	if err := cmd.Start(context.Background()); err != nil {
		t.Fatal(err)
	}
	if err := cmd.Resize(40, 100); err != nil {
		t.Fatal(err)
	}
	io.WriteString(stdinWriter, "ls\r")
	if err := cmd.Wait(); err != nil {
		t.Fatal(err)
	}

	q := (*requests)[0].URL.Query()
	if q.Get("tty") != "true" || q.Get("rows") != "24" || q.Get("cols") != "80" {
		t.Fatalf("query = %v", q)
	}
	want := `MessageText:{"cols":100,"rows":40,"type":"resize"},` + "MessageBinary:ls\r"
	if strings.Join(got, ",") != want || out.String() != "\x1b[1mok" {
		t.Fatalf("server got %q, client got %q", got, out.String())
	}
}

func TestAttach(t *testing.T) {
	client, requests := execServer(t, func(s *session) {
		s.info("s9", true)
		s.send(websocket.MessageBinary, []byte("$ "))
		s.text(`{"type": "exit", "exit_code": 2}`)
	})

	var out strings.Builder
	cmd := client.Sprites.Exec.Attach("box", "s9")
	cmd.Stdout = &out

	err := cmd.RunStreaming(context.Background())
	var exitErr *sprites.ExitError
	if out.String() != "$ " || !errors.As(err, &exitErr) || exitErr.Code != 2 || !cmd.TTY {
		t.Fatalf("out = %q, err = %v, tty = %v", out.String(), err, cmd.TTY)
	}
	if q := (*requests)[0].URL.Query(); q.Get("id") != "s9" || q.Has("cmd") {
		t.Fatalf("query = %v", q)
	}
}

func TestAttachLeavesStdinOpen(t *testing.T) {
	got := make(chan []byte, 1)
	client, _ := execServer(t, func(s *session) {
		s.info("s9", false)
		go func() {
			if _, data, err := s.conn.Read(context.Background()); err == nil {
				got <- data
			}
		}()
		// the sleep gives a stray stdin EOF time to arrive
		time.Sleep(100 * time.Millisecond)
		s.exit(0)
	})

	err := client.Sprites.Exec.Attach("box", "s9").RunStreaming(context.Background())
	if err != nil {
		t.Fatal(err)
	}

	select {
	case data := <-got:
		t.Fatalf("server got %q", data)
	default:
	}
}

func TestStdoutPipe(t *testing.T) {
	client, _ := execServer(t, func(s *session) {
		s.info("s1", false)
		s.stdin()
		s.frame(frameStdout, "one\n")
		s.frame(frameStdout, "two\n")
		s.exit(0)
	})

	ctx, cancel := context.WithCancel(context.Background())
	cmd := client.Sprites.Exec.Command("box", "seq", "2")
	stdout, err := cmd.StdoutPipe()
	if err != nil {
		t.Fatal(err)
	}

	if err := cmd.Start(ctx); err != nil {
		t.Fatal(err)
	}
	data, _ := io.ReadAll(stdout)
	// a cancel after a clean exit must not make Wait fail. The sleep lets the
	// exit finish before the cancel.
	time.Sleep(50 * time.Millisecond)
	cancel()

	if err := cmd.Wait(); err != nil || string(data) != "one\ntwo\n" {
		t.Fatalf("data = %q, err = %v", data, err)
	}
}

func TestStdinPipeClosesWhenTheCommandExits(t *testing.T) {
	client, _ := execServer(t, func(s *session) {
		s.info("s1", false)
		s.exit(0)
	})

	cmd := client.Sprites.Exec.Command("box", "head", "-1")
	stdin, _ := cmd.StdinPipe()

	if err := cmd.RunStreaming(context.Background()); err != nil {
		t.Fatal(err)
	}
	if _, err := io.WriteString(stdin, "late"); !errors.Is(err, io.ErrClosedPipe) {
		t.Fatalf("err = %v", err)
	}
}

func TestCancelKillsTheSession(t *testing.T) {
	signals := make(chan string, 1)
	client, _ := execServer(t, func(s *session) {
		s.info("s1", false)
		for {
			if typ, data := s.recv(); typ == websocket.MessageText {
				signals <- string(data)
				break
			}
		}
		s.exit(128 + 9)
	})

	ctx, cancel := context.WithCancel(context.Background())
	cmd := client.Sprites.Exec.Command("box", "sleep", "100")
	if err := cmd.Start(ctx); err != nil {
		t.Fatal(err)
	}
	cancel()

	if err := cmd.Wait(); !errors.Is(err, context.Canceled) {
		t.Fatalf("err = %v", err)
	}
	if got := <-signals; got != `{"signal":"KILL","type":"signal"}` {
		t.Fatalf("signal = %s", got)
	}
}

func TestLargeStdinRoundTrips(t *testing.T) {
	const maxFrame = 512 << 10
	in := make([]byte, 2<<20)
	rand.Read(in)

	client, _ := execServer(t, func(s *session) {
		s.conn.SetReadLimit(-1)
		s.info("s1", false)
		var got []byte
		for {
			_, data := s.recv()
			if len(data) > 1+maxFrame {
				t.Errorf("stdin frame of %d bytes", len(data))
			}
			if len(data) == 0 || data[0] == frameStdinEOF {
				break
			}
			got = append(got, data[1:]...)
		}
		for chunk := range slices.Chunk(got, 16<<10) {
			s.frame(frameStdout, string(chunk))
		}
		s.exit(0)
	})

	cmd := client.Sprites.Exec.Command("box", "cat")
	cmd.Stdin = bytes.NewReader(in)
	var out bytes.Buffer
	cmd.Stdout = &out
	if err := cmd.RunStreaming(context.Background()); err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(out.Bytes(), in) {
		t.Fatalf("stdout has %d bytes, want the %d sent", out.Len(), len(in))
	}
}

func TestCancelWhileTheCommandExits(t *testing.T) {
	client, _ := execServer(t, func(s *session) {
		s.info("s1", false)
		s.exit(7)
		s.conn.Read(context.Background())
	})

	for range 50 {
		ctx, cancel := context.WithCancel(context.Background())
		cmd := client.Sprites.Exec.Command("box", "true")
		if err := cmd.Start(ctx); err != nil {
			cancel()
			t.Fatal(err)
		}
		cancel()

		var exitErr *sprites.ExitError
		switch err := cmd.Wait(); {
		case errors.Is(err, context.Canceled):
		case errors.As(err, &exitErr) && exitErr.Code == 7:
		default:
			t.Fatalf("Wait = %v, want context.Canceled or exit status 7", err)
		}
	}
}

func TestReattachesAfterTheConnectionDrops(t *testing.T) {
	for _, tc := range []struct {
		name string
		drop func(*websocket.Conn)
	}{
		{"server restart", func(c *websocket.Conn) {
			c.Close(websocket.StatusServiceRestart, "server_restarting")
		}},
		{"going away", func(c *websocket.Conn) {
			c.Close(websocket.StatusGoingAway, "")
		}},
		{"try again later", func(c *websocket.Conn) {
			c.Close(websocket.StatusTryAgainLater, "provider_lane_closed")
		}},
		{"dropped connection", func(c *websocket.Conn) {
			c.CloseNow()
		}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			attempts := 0
			client, requests := execServer(t, func(s *session) {
				attempts++
				s.info("s1", false)
				if attempts == 1 {
					s.stdin()
					s.frame(frameStdout, "a")
					tc.drop(s.conn)
					return
				}
				s.frame(frameStdout, "b")
				s.exit(0)
			})

			var out strings.Builder
			cmd := client.Sprites.Exec.Command("box", "echo")
			cmd.Stdout = &out

			err := cmd.RunStreaming(context.Background())
			if err != nil || out.String() != "ab" {
				t.Fatalf("out = %q, err = %v", out.String(), err)
			}
			q := (*requests)[1].URL.Query()
			if q.Get("id") != "s1" || q.Get("output_offset") != "1" || q.Has("cmd") {
				t.Fatalf("reattach query = %v", q)
			}
		})
	}
}

func TestStdinFollowsTheReattach(t *testing.T) {
	dropped := make(chan struct{})
	attempts := 0
	client, _ := execServer(t, func(s *session) {
		attempts++
		s.info("s1", false)
		if attempts == 1 {
			s.recv()
			s.conn.Close(websocket.StatusServiceRestart, "server_restarting")
			close(dropped)
			return
		}
		s.frame(frameStdout, s.stdin())
		s.exit(0)
	})

	cmd := client.Sprites.Exec.Command("box", "cat", "-")
	stdin, _ := cmd.StdinPipe()
	var out strings.Builder
	cmd.Stdout = &out
	if err := cmd.Start(context.Background()); err != nil {
		t.Fatal(err)
	}

	io.WriteString(stdin, "a")
	// after the close, "b" hits the dead socket and must be resent
	<-dropped
	io.WriteString(stdin, "b")
	stdin.Close()

	if err := cmd.Wait(); err != nil || out.String() != "b" {
		t.Fatalf("out = %q, err = %v", out.String(), err)
	}
}

func TestSessionFailures(t *testing.T) {
	for _, tc := range []struct {
		name     string
		handle   func(s *session, attempt int)
		want     []string
		attempts int
	}{
		{
			name: "error during the session",
			handle: func(s *session, _ int) {
				s.info("s1", false)
				s.stdin()
				s.text(`{"type": "error", "error": "session not found"}`)
			},
			want:     []string{"session not found"},
			attempts: 1,
		},
		{
			name: "oversized message",
			handle: func(s *session, _ int) {
				s.info("s1", false)
				s.stdin()
				// the client hangs up mid-message, so this write fails
				s.conn.Write(context.Background(), websocket.MessageBinary, make([]byte, 3<<20))
			},
			want:     []string{"message too big"},
			attempts: 1,
		},
		{
			name: "session gone after a restart",
			handle: func(s *session, attempt int) {
				if attempt > 1 {
					s.conn.Close(websocket.StatusInternalError, "not_found")
					return
				}
				s.info("s1", false)
				s.stdin()
				s.conn.Close(websocket.StatusServiceRestart, "server_restarting")
			},
			want:     []string{"server_restarting", "not_found"},
			attempts: 2,
		},
	} {
		t.Run(tc.name, func(t *testing.T) {
			attempt := 0
			client, requests := execServer(t, func(s *session) {
				attempt++
				tc.handle(s, attempt)
			})

			err := client.Sprites.Exec.Command("box", "true").RunStreaming(context.Background())
			if err == nil || len(*requests) != tc.attempts {
				t.Fatalf("err = %v after %d requests", err, len(*requests))
			}
			for _, want := range tc.want {
				if !strings.Contains(err.Error(), want) {
					t.Fatalf("err = %v, want %q", err, want)
				}
			}
		})
	}
}

func TestExecErrorNamesTheRequestAndSession(t *testing.T) {
	for _, tc := range []struct {
		name      string
		handle    func(s *session, attempt int)
		requestID string
		sessionID string
		closeCode websocket.StatusCode
		want      string
	}{
		{
			name: "closed before session_info",
			handle: func(s *session, _ int) {
				s.conn.Close(websocket.StatusInternalError, "not_found")
			},
			requestID: "req-1",
			closeCode: websocket.StatusInternalError,
			want:      "sprites: exec session closed: not_found (1011) [request req-1]",
		},
		{
			name: "no session_info",
			handle: func(s *session, _ int) {
				s.text(`{"type": "hello"}`)
			},
			requestID: "req-1",
			closeCode: -1,
			want:      `sprites: expected session_info, got "{\"type\": \"hello\"}" [request req-1]`,
		},
		{
			name: "closed during the session",
			handle: func(s *session, _ int) {
				s.info("s1", false)
				s.conn.Close(websocket.StatusInternalError, "internal_error")
			},
			requestID: "req-1",
			sessionID: "s1",
			closeCode: websocket.StatusInternalError,
			want:      "sprites: exec session closed: internal_error (1011) [request req-1, session s1]",
		},
		{
			name: "error message",
			handle: func(s *session, _ int) {
				s.info("s1", false)
				s.text(`{"type": "error", "error": "boom"}`)
			},
			requestID: "req-1",
			sessionID: "s1",
			closeCode: -1,
			want:      "sprites: boom [request req-1, session s1]",
		},
		{
			name: "failed reattach",
			handle: func(s *session, attempt int) {
				if attempt > 1 {
					s.conn.Close(websocket.StatusInternalError, "not_found")
					return
				}
				s.info("s1", false)
				s.conn.Close(websocket.StatusServiceRestart, "server_restarting")
			},
			requestID: "req-1",
			sessionID: "s1",
			closeCode: websocket.StatusServiceRestart,
			want: "sprites: exec session closed: server_restarting (1012) [request req-1, session s1]; " +
				"reattach failed: sprites: exec session closed: not_found (1011) [request req-2, session s1]",
		},
		{
			name: "closed after a reattach",
			handle: func(s *session, attempt int) {
				s.info("s1", false)
				if attempt > 1 {
					s.conn.Close(websocket.StatusInternalError, "internal_error")
					return
				}
				s.conn.Close(websocket.StatusServiceRestart, "server_restarting")
			},
			requestID: "req-2",
			sessionID: "s1",
			closeCode: websocket.StatusInternalError,
			want:      "sprites: exec session closed: internal_error (1011) [request req-2, session s1]",
		},
	} {
		t.Run(tc.name, func(t *testing.T) {
			attempt := 0
			client, _ := execServer(t, func(s *session) {
				attempt++
				tc.handle(s, attempt)
			})

			err := client.Sprites.Exec.Command("box", "true").RunStreaming(context.Background())
			var execErr *sprites.ExecError
			if !errors.As(err, &execErr) {
				t.Fatalf("err = %#v, want an *ExecError", err)
			}
			if execErr.RequestID != tc.requestID || execErr.SessionID != tc.sessionID {
				t.Fatalf("request = %q, session = %q", execErr.RequestID, execErr.SessionID)
			}
			if got := websocket.CloseStatus(err); got != tc.closeCode {
				t.Fatalf("close status = %d, want %d", got, tc.closeCode)
			}
			if err.Error() != tc.want {
				t.Fatalf("err = %q\nwant  %q", err, tc.want)
			}
		})
	}
}

func TestMissingSprite(t *testing.T) {
	client, _ := execServer(t, func(s *session) {})

	for name, run := range map[string]func(*sprites.Cmd) error{
		"Start": func(c *sprites.Cmd) error { return c.Start(context.Background()) },
		"Run":   func(c *sprites.Cmd) error { return c.Run(context.Background(), 0) },
	} {
		cmd := client.Sprites.Exec.Command("nope", "true")
		stdout, _ := cmd.StdoutPipe()

		err := run(cmd)
		var apiErr *sprites.Error
		if !errors.As(err, &apiErr) ||
			apiErr.StatusCode != http.StatusNotFound ||
			apiErr.Message != "no such sprite" {
			t.Fatalf("%s: err = %v", name, err)
		}
		if _, err := io.ReadAll(stdout); err != nil {
			t.Fatalf("%s: stdout: %v", name, err)
		}
	}
}

// postServer answers POST /exec with events as NDJSON and records the request
// body.
func postServer(t *testing.T, events ...string) (*sprites.Client, *string) {
	t.Helper()

	var body string
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		data, _ := io.ReadAll(r.Body)
		body = string(data)
		if r.Method != "POST" || r.URL.Path != "/sprites/box/exec" || r.URL.RawQuery != "" {
			t.Errorf("request = %s %s", r.Method, r.URL)
		}

		w.Header().Set("Content-Type", "application/x-ndjson")
		io.WriteString(w, strings.Join(events, "\n")+"\n")
	}))
	t.Cleanup(srv.Close)

	client := sprites.NewClient(sprites.WithBaseURL(srv.URL), sprites.WithToken("tok"))
	return client, &body
}

func TestRunPostsTheCommand(t *testing.T) {
	client, body := postServer(t,
		`{"type": "exec_status", "status": "running"}`,
		`{"type": "stdout", "data": "out "}`,
		`{"type": "stderr", "data": "err"}`,
		`{"type": "exec", "exit_status": 0, "stdout": "out ", "stderr": "err"}`,
	)

	cmd := client.Sprites.Exec.Command("box", "ls", "-la")
	cmd.Env, cmd.Dir = []string{"A=1=2"}, "/app"

	out, err := cmd.CombinedOutput(context.Background(), 90*time.Second)
	if err != nil || string(out) != "out err" {
		t.Fatalf("out = %q, err = %v", out, err)
	}

	var sent map[string]any
	json.Unmarshal([]byte(*body), &sent)
	got, _ := json.Marshal(sent)
	want := `{"argv":["ls","-la"],"dir":"/app","env":{"A":"1=2"},"output_encoding":"base64","timeout_ms":90000}`
	if string(got) != want {
		t.Fatalf("body = %s", got)
	}
}

func TestRunKeepsTheExactBytes(t *testing.T) {
	// the euro sign is split between the first two events
	client, _ := postServer(t,
		`{"type": "stdout", "data": "`+base64.StdEncoding.EncodeToString([]byte("caf\xe9 \xe2"))+`", "encoding": "base64"}`,
		`{"type": "stdout", "data": "`+base64.StdEncoding.EncodeToString([]byte("\x82\xac\x00\xff"))+`", "encoding": "base64"}`,
		`{"type": "stderr", "data": "`+base64.StdEncoding.EncodeToString([]byte("bad \xfe"))+`", "encoding": "base64"}`,
		`{"type": "exec", "exit_status": 2}`,
	)

	out, err := client.Sprites.Exec.Command("box", "cat").Output(context.Background(), 0)
	var exitErr *sprites.ExitError
	if !errors.As(err, &exitErr) || string(exitErr.Stderr) != "bad \xfe" {
		t.Fatalf("err = %#v", err)
	}
	if want := "caf\xe9 \u20ac\x00\xff"; string(out) != want {
		t.Fatalf("out = %q, want %q", out, want)
	}
}

func TestRunRefusesOutputItCannotDecode(t *testing.T) {
	for _, event := range []string{
		`{"type": "stdout", "data": "not base64!", "encoding": "base64"}`,
		`{"type": "stdout", "data": "6869", "encoding": "hex"}`,
	} {
		client, _ := postServer(t, event, `{"type": "exec", "exit_status": 0}`)
		if out, err := client.Sprites.Exec.Command("box", "cat").Output(context.Background(), 0); err == nil {
			t.Errorf("%s: out = %q with no error", event, out)
		}
	}
}

func TestRunReportsTheExit(t *testing.T) {
	client, _ := postServer(t,
		`{"type": "stderr", "data": "nope"}`,
		`{"type": "exec", "exit_status": 2}`,
	)

	_, err := client.Sprites.Exec.Command("box", "false").Output(context.Background(), 0)
	var exitErr *sprites.ExitError
	if !errors.As(err, &exitErr) || exitErr.Code != 2 || string(exitErr.Stderr) != "nope" {
		t.Fatalf("err = %#v", err)
	}

	client, body := postServer(t, `{"type": "error", "error": "exec_timeout"}`)

	err = client.Sprites.Exec.Command("box", "sleep", "9").Run(context.Background(), 0)
	var apiErr *sprites.Error
	if !errors.As(err, &apiErr) || apiErr.Message != "exec_timeout" {
		t.Fatalf("err = %v", err)
	}
	if strings.Contains(*body, "timeout_ms") {
		t.Fatalf("body = %s", *body)
	}
}

func TestRunRejectsStdin(t *testing.T) {
	client, body := postServer(t, `{"type": "exec", "exit_status": 0}`)
	cmd := client.Sprites.Exec.Command("box", "cat")
	cmd.Stdin = strings.NewReader("x")

	if err := cmd.Run(context.Background(), 0); err == nil || *body != "" {
		t.Fatalf("Run sent %q with stdin set: %v", *body, err)
	}
}
