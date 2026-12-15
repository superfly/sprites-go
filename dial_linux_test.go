package sprites_test

import (
	"bytes"
	"context"
	"crypto/rand"
	"errors"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"os"
	"os/exec"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"testing"
	"time"

	"github.com/coder/websocket"
	sprites "github.com/superfly/sprites-go/v2"
)

// localSprite is a fake API whose exec sessions run their command here.
type localSprite struct {
	client *sprites.Client
	active atomic.Int32

	// drop, if set, reports whether the nth stdin message is lost.
	drop func(n int) bool

	// split makes each stdin message arrive in two parts.
	split bool

	// hold, if set, holds up output after the first message until it is closed.
	hold chan struct{}
}

// newLocalSprite returns a localSprite, or skips the test if there is no bash.
func newLocalSprite(t *testing.T) *localSprite {
	t.Helper()
	if _, err := exec.LookPath("bash"); err != nil {
		t.Skip(err)
	}

	sprite := &localSprite{}
	var mu sync.Mutex
	agents := map[string]*agent{}
	mux := http.NewServeMux()
	mux.HandleFunc("GET /sprites/box/exec", func(w http.ResponseWriter, r *http.Request) {
		conn, err := websocket.Accept(w, r, nil)
		if err != nil {
			t.Error(err)
			return
		}
		defer conn.Close(websocket.StatusNormalClosure, "")
		conn.SetReadLimit(1 << 20)
		sprite.active.Add(1)
		defer sprite.active.Add(-1)

		a := &agent{cmd: exec.Command(r.URL.Query()["cmd"][0], r.URL.Query()["cmd"][1:]...)}
		mu.Lock()
		id := fmt.Sprint("s", len(agents))
		agents[id] = a
		mu.Unlock()
		s := &session{t: t, conn: conn}
		s.info(id, false)
		a.run(s, sprite)
	})
	mux.HandleFunc("POST /sprites/box/exec/{id}/kill", func(w http.ResponseWriter, r *http.Request) {
		mu.Lock()
		a := agents[r.PathValue("id")]
		mu.Unlock()
		go a.kill()
		w.Header().Set("Content-Type", "application/json")
		io.WriteString(w, `{}`)
	})
	srv := httptest.NewServer(mux)
	t.Cleanup(srv.Close)
	sprite.client = sprites.NewClient(sprites.WithBaseURL(srv.URL), sprites.WithToken("tok"))

	return sprite
}

// agent runs a command as the agent in a Sprite does: in a process group of
// its own, doing one thing at a time. A blocked write to stdin holds up output
// and signals.
type agent struct {
	mu  sync.Mutex
	cmd *exec.Cmd
}

func (a *agent) run(s *session, sprite *localSprite) {
	a.mu.Lock()
	a.cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
	stdin, _ := a.cmd.StdinPipe()
	stdout, _ := a.cmd.StdoutPipe()
	stderr, _ := a.cmd.StderrPipe()
	err := a.cmd.Start()
	a.mu.Unlock()
	if err != nil {
		s.t.Error(err)
		return
	}

	var output sync.WaitGroup
	for stream, r := range map[byte]io.Reader{frameStdout: stdout, frameStderr: stderr} {
		output.Go(func() {
			buf := make([]byte, 8<<10)
			for {
				n, err := r.Read(buf)
				if err != nil {
					return
				}
				a.mu.Lock()
				s.conn.Write(context.Background(), websocket.MessageBinary, append([]byte{stream}, buf[:n]...))
				a.mu.Unlock()
				if sprite.hold != nil {
					<-sprite.hold
				}
			}
		})
	}
	go func() {
		defer stdin.Close()
		for n := 0; ; n++ {
			_, data, err := s.conn.Read(context.Background())
			if err != nil || data[0] == frameStdinEOF {
				return
			}
			if sprite.drop != nil && sprite.drop(n) {
				continue
			}
			data = data[1:]
			a.mu.Lock()
			if sprite.split {
				stdin.Write(data[:len(data)/2])
				time.Sleep(20 * time.Millisecond)
				data = data[len(data)/2:]
			}
			stdin.Write(data)
			a.mu.Unlock()
		}
	}()
	state, err := a.cmd.Process.Wait()
	if err != nil {
		s.t.Error(err)
		return
	}
	stdin.Close()
	output.Wait()
	s.conn.Write(context.Background(), websocket.MessageBinary, []byte{frameExit, byte(state.ExitCode())})
}

func (a *agent) kill() {
	a.mu.Lock()
	defer a.mu.Unlock()
	syscall.Kill(-a.cmd.Process.Pid, syscall.SIGKILL)
}

// checkNoSessions checks that every exec session ends.
func (l *localSprite) checkNoSessions(t *testing.T) {
	t.Helper()
	for range 100 {
		if l.active.Load() == 0 {
			return
		}
		time.Sleep(20 * time.Millisecond)
	}
	t.Errorf("%d sessions still running", l.active.Load())
}

// tcpServer serves each connection with handle and returns its address.
func tcpServer(t *testing.T, handle func(*net.TCPConn)) string {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { l.Close() })
	go func() {
		for {
			conn, err := l.Accept()
			if err != nil {
				return
			}
			go func() {
				defer conn.Close()
				handle(conn.(*net.TCPConn))
			}()
		}
	}()

	return l.Addr().String()
}

// refusedAddr returns an address nothing listens on.
func refusedAddr(t *testing.T) string {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()

	return l.Addr().String()
}

func randomBytes(n int) []byte {
	data := make([]byte, n)
	rand.Read(data)
	return data
}

func TestRelayServesHTTPTransport(t *testing.T) {
	t.Parallel()
	sprite := newLocalSprite(t)
	body := randomBytes(300 << 10)
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		io.Copy(w, r.Body)
	}))
	defer srv.Close()

	transport := &http.Transport{DialContext: func(ctx context.Context, _, addr string) (net.Conn, error) {
		return sprite.client.Sprites.Exec.Dial(ctx, "box", addr)
	}}
	var requests sync.WaitGroup
	for range 5 {
		requests.Go(func() {
			resp, err := (&http.Client{Transport: transport}).Post(srv.URL, "", bytes.NewReader(body))
			if err != nil {
				t.Error(err)
				return
			}
			defer resp.Body.Close()
			if got, err := io.ReadAll(resp.Body); err != nil || !bytes.Equal(got, body) {
				t.Errorf("got %d bytes, %v", len(got), err)
			}
		})
	}
	requests.Wait()
	transport.CloseIdleConnections()
	sprite.checkNoSessions(t)
}

func TestRelayTellsRefusedFromClosed(t *testing.T) {
	t.Parallel()
	sprite := newLocalSprite(t)

	_, err := sprite.client.Sprites.Exec.Dial(t.Context(), "box", refusedAddr(t))
	opErr := (*net.OpError)(nil)
	if !errors.As(err, &opErr) || opErr.Op != "dial" || !strings.Contains(err.Error(), "Connection refused") {
		t.Errorf("refused: %v", err)
	}

	conn := dialBox(t, sprite.client, tcpServer(t, func(*net.TCPConn) {}))
	if got, err := io.ReadAll(conn); err != nil || len(got) != 0 {
		t.Errorf("closed at once: read %q, %v", got, err)
	}
	if err := conn.Close(); err != nil {
		t.Error(err)
	}
	sprite.checkNoSessions(t)
}

func TestRelayEchoesMoreThanItBuffers(t *testing.T) {
	t.Parallel()
	sprite := newLocalSprite(t)
	conn := dialBox(t, sprite.client, tcpServer(t, func(conn *net.TCPConn) { io.Copy(conn, conn) }))

	data := randomBytes(16 << 20)
	go conn.Write(data)
	got := make([]byte, len(data))
	// Start reading late, so every buffer on the way fills.
	time.Sleep(200 * time.Millisecond)
	if _, err := io.ReadFull(conn, got); err != nil || !bytes.Equal(got, data) {
		t.Fatalf("echo differs, %v", err)
	}
	if err := conn.Close(); err != nil {
		t.Error(err)
	}
}

func TestRelayCloseDeliversWhatWasWritten(t *testing.T) {
	t.Parallel()
	sprite := newLocalSprite(t)
	received := make(chan []byte, 1)
	conn := dialBox(t, sprite.client, tcpServer(t, func(conn *net.TCPConn) {
		time.Sleep(200 * time.Millisecond)
		got, _ := io.ReadAll(conn)
		received <- got
	}))

	data := randomBytes(12 << 20)
	if _, err := conn.Write(data); err != nil {
		t.Fatal(err)
	}
	if err := conn.Close(); err != nil {
		t.Error(err)
	}
	if got := <-received; !bytes.Equal(got, data) {
		t.Errorf("received %d bytes of %d", len(got), len(data))
	}
	sprite.checkNoSessions(t)
}

func TestRelayCloseEndsAStalledConnection(t *testing.T) {
	t.Parallel()
	sprite := newLocalSprite(t)
	release := make(chan struct{})
	defer close(release)
	addr := tcpServer(t, func(conn *net.TCPConn) {
		conn.SetReadBuffer(4 << 10)
		<-release
	})

	// Small frames, a little over half a page, waste the most room in a pipe.
	// They only do so if they arrive one by one, after the rest has mostly
	// filled the socket.
	var stalled sync.WaitGroup
	for _, small := range []bool{false, true} {
		stalled.Go(func() {
			conn := dialBox(t, sprite.client, addr)
			var err error
			for n := 0; err == nil; {
				p := make([]byte, 32<<10)
				if small && n > 2<<20 {
					p = p[:2045]
					time.Sleep(5 * time.Millisecond)
				}
				conn.SetWriteDeadline(time.Now().Add(2 * time.Second))
				_, err = conn.Write(p)
				n += len(p)
			}
			if !errors.Is(err, os.ErrDeadlineExceeded) {
				t.Errorf("write: %v", err)
			}
			if err := conn.Close(); err == nil || !strings.Contains(err.Error(), "killed") {
				t.Errorf("small %v: Close returned %v", small, err)
			}
		})
	}
	stalled.Wait()
	sprite.checkNoSessions(t)
}

func TestRelayCloseDropsUnreadOutput(t *testing.T) {
	t.Parallel()
	sprite := newLocalSprite(t)
	conn := dialBox(t, sprite.client, tcpServer(t, func(conn *net.TCPConn) {
		conn.Write(make([]byte, 64<<20))
	}))

	time.Sleep(500 * time.Millisecond)
	if err := conn.Close(); err != nil {
		t.Error(err)
	}
	sprite.checkNoSessions(t)
}

func TestRelayWritesAheadOfReads(t *testing.T) {
	t.Parallel()
	sprite := newLocalSprite(t)
	conn := dialBox(t, sprite.client, tcpServer(t, func(conn *net.TCPConn) {
		for buf := make([]byte, 1000); ; {
			if _, err := io.ReadFull(conn, buf); err != nil {
				return
			}
			conn.Write([]byte("+OK\r\n"))
		}
	}))

	conn.SetDeadline(time.Now().Add(30 * time.Second))
	for range 1000 {
		if _, err := conn.Write(make([]byte, 1000)); err != nil {
			t.Fatal(err)
		}
	}
	got := make([]byte, 5*1000)
	if _, err := io.ReadFull(conn, got); err != nil || string(got) != strings.Repeat("+OK\r\n", 1000) {
		t.Errorf("replies differ, %v", err)
	}
}

func TestRelayReadsTheReplyWhenWritesFail(t *testing.T) {
	t.Parallel()
	sprite := newLocalSprite(t)
	sprite.hold = make(chan struct{})
	// The relay can't read all of this until hold is closed.
	reply := randomBytes(160 << 10)
	closed := make(chan struct{})
	conn := dialBox(t, sprite.client, tcpServer(t, func(conn *net.TCPConn) {
		conn.Write(reply)
		io.CopyN(io.Discard, conn, 10)
		// Closing with input unread resets the connection, which discards any
		// of the reply still on its way. By now it has all arrived.
		time.Sleep(200 * time.Millisecond)
		conn.Close()
		close(closed)
	}))

	conn.Write(make([]byte, 100))
	<-closed
	stopped := make(chan struct{})
	go func() {
		defer close(stopped)
		for {
			if _, err := conn.Write(make([]byte, 1000)); err != nil {
				return
			}
			time.Sleep(time.Millisecond)
		}
	}()
	// Let a whole window arrive after the first failed write.
	time.Sleep(500 * time.Millisecond)
	close(sprite.hold)
	got := make([]byte, len(reply))
	if _, err := io.ReadFull(conn, got); err != nil || !bytes.Equal(got, reply) {
		t.Fatalf("reply differs, %v", err)
	}
	<-stopped
	sprite.checkNoSessions(t)
}

func TestRelayReportsAReset(t *testing.T) {
	t.Parallel()
	sprite := newLocalSprite(t)
	conn := dialBox(t, sprite.client, tcpServer(t, func(conn *net.TCPConn) {
		io.ReadFull(conn, make([]byte, 1))
		conn.SetLinger(0)
	}))

	conn.Write([]byte("x"))
	if _, err := conn.Read(make([]byte, 1)); err == nil || !strings.Contains(err.Error(), "Connection reset") {
		t.Errorf("read: %v", err)
	}
}

func TestRelayReportsAResetThatAWriteMeets(t *testing.T) {
	t.Parallel()
	sprite := newLocalSprite(t)
	sprite.hold = make(chan struct{})
	reset := make(chan struct{})
	conn := dialBox(t, sprite.client, tcpServer(t, func(conn *net.TCPConn) {
		conn.Write(make([]byte, 160<<10))
		time.Sleep(200 * time.Millisecond)
		conn.SetLinger(0)
		conn.Close()
		close(reset)
	}))

	// The write fails while what came before the reset is still unread.
	<-reset
	conn.Write([]byte("x"))
	time.Sleep(200 * time.Millisecond)
	close(sprite.hold)
	if _, err := io.ReadAll(conn); err == nil || !strings.Contains(err.Error(), "Connection reset") {
		t.Errorf("read: %v", err)
	}
	if err := conn.Close(); err == nil {
		t.Error("Close did not report the reset")
	}
}

func TestRelayCloseAfterTheOtherSideIsNotAFailure(t *testing.T) {
	t.Parallel()
	sprite := newLocalSprite(t)
	addr := tcpServer(t, func(conn *net.TCPConn) { io.ReadFull(conn, make([]byte, 4)) })

	// The other side closes as the message arrives, so it may not be confirmed.
	for range 50 {
		conn := dialBox(t, sprite.client, addr)
		if _, err := conn.Write([]byte("QUIT")); err != nil {
			t.Fatal(err)
		}
		if err := conn.Close(); err != nil {
			t.Fatal(err)
		}
	}
}

func TestRelayFailsWhenInputIsLost(t *testing.T) {
	t.Parallel()
	sprite := newLocalSprite(t)
	sprite.drop = func(n int) bool { return n == 1 }
	received := make(chan []byte, 1)
	conn := dialBox(t, sprite.client, tcpServer(t, func(conn *net.TCPConn) {
		got, _ := io.ReadAll(conn)
		received <- got
	}))

	for _, p := range []string{"one", "two", "three"} {
		conn.Write([]byte(p))
	}
	if _, err := conn.Read(make([]byte, 1)); err == nil || !strings.Contains(err.Error(), "input was lost") {
		t.Errorf("read: %v", err)
	}
	if got := <-received; string(got) != "one" {
		t.Errorf("received %q", got)
	}
	sprite.checkNoSessions(t)
}

func TestRelayReassemblesSplitInput(t *testing.T) {
	t.Parallel()
	sprite := newLocalSprite(t)
	sprite.split = true
	conn := dialBox(t, sprite.client, tcpServer(t, func(conn *net.TCPConn) { io.Copy(conn, conn) }))

	data := randomBytes(100 << 10)
	go conn.Write(data)
	got := make([]byte, len(data))
	conn.SetReadDeadline(time.Now().Add(10 * time.Second))
	if _, err := io.ReadFull(conn, got); err != nil || !bytes.Equal(got, data) {
		t.Errorf("echo differs, %v", err)
	}
}

func TestRelayDeadlinesAndConcurrentClose(t *testing.T) {
	t.Parallel()
	sprite := newLocalSprite(t)
	conn := dialBox(t, sprite.client, tcpServer(t, func(conn *net.TCPConn) { io.Copy(conn, conn) }))

	conn.SetDeadline(time.Now().Add(20 * time.Millisecond))
	_, err := conn.Read(make([]byte, 1))
	if netErr := net.Error(nil); !errors.As(err, &netErr) || !netErr.Timeout() {
		t.Fatalf("read past the deadline: %v", err)
	}
	conn.SetDeadline(time.Time{})
	conn.Write([]byte("ok"))
	got := make([]byte, 2)
	if _, err := io.ReadFull(conn, got); err != nil || string(got) != "ok" {
		t.Fatalf("after the deadline: %q, %v", got, err)
	}

	var users sync.WaitGroup
	for _, use := range []func([]byte) (int, error){conn.Read, conn.Write} {
		users.Go(func() {
			for {
				if _, err := use(make([]byte, 1000)); err != nil {
					if !errors.Is(err, net.ErrClosed) {
						t.Errorf("after Close: %v", err)
					}
					return
				}
			}
		})
	}
	time.Sleep(50 * time.Millisecond)
	for range 3 {
		users.Go(func() { conn.Close() })
	}
	users.Wait()
	sprite.checkNoSessions(t)
}

func TestForward(t *testing.T) {
	t.Parallel()
	sprite := newLocalSprite(t)
	addr := tcpServer(t, func(conn *net.TCPConn) { io.Copy(conn, conn) })
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithCancel(t.Context())
	forwarded := make(chan error, 1)
	go func() {
		forwarded <- sprite.client.Sprites.Exec.Forward(ctx, "box", l, addr, func(err error) { t.Error(err) })
	}()

	var conns []net.Conn
	for i := range 4 {
		conn, err := net.Dial("tcp", l.Addr().String())
		if err != nil {
			t.Fatal(err)
		}
		defer conn.Close()
		conns = append(conns, conn)
		fmt.Fprintf(conn, "conn %d", i)
	}
	for i, conn := range conns {
		got := make([]byte, 6)
		if _, err := io.ReadFull(conn, got); err != nil || string(got) != fmt.Sprintf("conn %d", i) {
			t.Fatalf("conn %d: %q, %v", i, got, err)
		}
	}

	cancel()
	if err := <-forwarded; err != context.Canceled {
		t.Errorf("Forward = %v", err)
	}
	for _, conn := range conns {
		if _, err := conn.Read(make([]byte, 1)); err == nil {
			t.Error("a connection outlived Forward")
		}
	}
	if _, err := l.Accept(); !errors.Is(err, net.ErrClosed) {
		t.Errorf("listener: %v", err)
	}
	sprite.checkNoSessions(t)
}

func TestForwardReportsAFailedConnectionAndGoesOn(t *testing.T) {
	t.Parallel()
	sprite := newLocalSprite(t)
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	failed := make(chan error, 2)
	forwarded := make(chan error, 1)
	go func() {
		forwarded <- sprite.client.Sprites.Exec.Forward(t.Context(), "box", l, refusedAddr(t), func(err error) { failed <- err })
	}()

	for range 2 {
		conn, err := net.Dial("tcp", l.Addr().String())
		if err != nil {
			t.Fatal(err)
		}
		if _, err := conn.Read(make([]byte, 1)); !errors.Is(err, syscall.ECONNRESET) {
			t.Errorf("local read: %v", err)
		}
		conn.Close()
		if err := <-failed; !strings.Contains(err.Error(), "Connection refused") {
			t.Errorf("onError got %v", err)
		}
	}

	l.Close()
	if err := <-forwarded; !errors.Is(err, net.ErrClosed) {
		t.Errorf("Forward = %v", err)
	}
}
