package sprites

import (
	"errors"
	"net"
	"net/http"
	"net/http/httptest"
	"strings"
	"testing"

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

func TestExecCloseDuringWrite(t *testing.T) {
	a, finish := recordMessages(t, false)
	cmd := &wsCmd{conn: a.conn, adapter: a}

	// The unbuffered send hands the message to writeLoop. Close before
	// waiting for its result, as runIO can do on disconnect.
	result := make(chan error, 1)
	a.writeChan <- writeRequest{messageType: websocket.BinaryMessage, data: []byte("stdin"), result: result}
	cmd.Close()
	msgs := finish()
	<-a.writerDone

	// The close frame may win the race, but a successful write must arrive.
	if err := <-result; err == nil && (len(msgs) != 1 || string(msgs[0]) != "stdin") {
		t.Fatalf("successful write delivered %q", msgs)
	}
}
