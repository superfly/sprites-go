package sprites

import (
	"errors"
	"net"
	"net/http"
	"net/http/httptest"
	"strings"
	"testing"
	"time"

	"github.com/gorilla/websocket"
)

func TestSignalReturnsAcceptedWriteResultDuringClose(t *testing.T) {
	a := &wsAdapter{writeChan: make(chan writeRequest), done: make(chan struct{})}
	cmd := &wsCmd{adapter: a}
	result := make(chan error, 1)
	go func() { result <- cmd.Signal("INT") }()
	req := <-a.writeChan
	close(a.done)
	req.result <- nil
	if err := <-result; err != nil {
		t.Fatalf("accepted signal write returned %v", err)
	}
	if err := cmd.Signal("INT"); err == nil {
		t.Fatal("signal succeeded after adapter closed")
	}
}

func TestSignalReturnsSocketWriteFailure(t *testing.T) {
	server := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		conn, err := (&websocket.Upgrader{}).Upgrade(w, r, nil)
		if err == nil {
			defer conn.Close()
			_, _, _ = conn.ReadMessage()
		}
	}))
	defer server.Close()
	conn, resp, err := websocket.DefaultDialer.Dial("ws"+strings.TrimPrefix(server.URL, "http"), nil)
	if resp != nil {
		defer resp.Body.Close()
	}
	if err != nil {
		t.Fatal(err)
	}
	a := newWSAdapter(conn, false)
	defer a.Close()
	if cap(a.writeChan) != 0 {
		t.Fatal("a signal write must hand off directly to the writer")
	}
	if err := conn.Close(); err != nil {
		t.Fatal(err)
	}
	cmd := &wsCmd{adapter: a}
	if err := cmd.Signal("INT"); !errors.Is(err, net.ErrClosed) {
		t.Fatalf("signal returned %v, want closed socket error", err)
	}
}

// Gorilla requests a buffer inside WriteMessage, after checking that the
// connection is open and before reading the write deadline.
type writeGate chan struct{}

func (g writeGate) Get() any {
	<-g

	return nil
}

func (writeGate) Put(any) {}

func TestExecCloseDuringWrite(t *testing.T) {
	gate := make(writeGate)
	a, finish := recordMessages(t, false, gate)
	cmd := &wsCmd{conn: a.conn, adapter: a}

	// Send a control frame first so the client's first-use mask key
	// initialization doesn't synchronize the two writes under -race.
	if err := a.conn.WriteControl(websocket.PongMessage, nil, time.Now().Add(time.Second)); err != nil {
		finish()
		t.Fatal(err)
	}

	result := make(chan error, 1)
	go func() { result <- a.WriteRaw([]byte("stdin")) }()

	// Let the pending write and Close proceed from the same point.
	select {
	case gate <- struct{}{}:
	case err := <-result:
		finish()
		t.Fatalf("write returned before requesting a buffer: %v", err)
	case <-time.After(5 * time.Second):
		close(gate)
		finish()
		t.Fatal("writer never requested a buffer")
	}
	cmd.Close()
	msgs := finish()
	<-a.writerDone

	// The close frame may win the race, but a successful write must arrive.
	if err := <-result; err == nil && (len(msgs) != 1 || string(msgs[0]) != "stdin") {
		t.Fatalf("successful write delivered %q", msgs)
	}
}
