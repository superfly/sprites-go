package sprites

import (
	"bytes"
	"crypto/rand"
	"io"
	"net/http"
	"net/http/httptest"
	"strings"
	"testing"

	"github.com/gorilla/websocket"
)

const mib = 1024 * 1024

// randomBytes returns n random bytes.
func randomBytes(t *testing.T, n int) []byte {
	t.Helper()
	b := make([]byte, n)
	if _, err := rand.Read(b); err != nil {
		t.Fatal(err)
	}

	return b
}

// reassembleStdin checks that every frame but the last is a stdin chunk of at
// most stdinChunkSize bytes, that the last is the EOF, and returns the payload.
func reassembleStdin(t *testing.T, frames []recordedStreamFrame) []byte {
	t.Helper()
	if len(frames) == 0 {
		t.Fatal("no frames")
	}
	last := frames[len(frames)-1]
	if last.stream != StreamStdinEOF || len(last.data) != 0 {
		t.Fatalf("last frame = stream %d len %d, want empty EOF", last.stream, len(last.data))
	}
	var out []byte
	for i, f := range frames[:len(frames)-1] {
		if f.stream != StreamStdin {
			t.Fatalf("frame %d stream = %d, want stdin", i, f.stream)
		}
		if len(f.data) > stdinChunkSize {
			t.Fatalf("frame %d carries %d bytes, more than %d", i, len(f.data), stdinChunkSize)
		}
		out = append(out, f.data...)
	}

	return out
}

func TestStdinChunkSizeFitsSprites2FrameLimit(t *testing.T) {
	if stdinChunkSize != 512*1024 {
		t.Fatalf("stdinChunkSize = %d, want 512 KiB", stdinChunkSize)
	}
}

func TestCopyNonTTYStdinSplitsLargeWrite(t *testing.T) {
	// bytes.Reader implements io.WriterTo, so io.Copy hands over all 17 MiB in one Write.
	input := randomBytes(t, 17*mib)
	socket := &recordingStreamSocket{}

	n, err := copyNonTTYStdin(socket, bytes.NewReader(input))
	if err != nil {
		t.Fatalf("copyNonTTYStdin() error = %v", err)
	}
	if n != int64(len(input)) {
		t.Fatalf("copied %d bytes, want %d", n, len(input))
	}
	if len(socket.frames) != 35 {
		t.Fatalf("got %d frames, want 34 stdin chunks and EOF", len(socket.frames))
	}
	if !bytes.Equal(reassembleStdin(t, socket.frames), input) {
		t.Fatal("reassembled stdin differs from input")
	}
}

func TestCopyNonTTYStdinKeepsSeveralWritesInOrder(t *testing.T) {
	parts := [][]byte{randomBytes(t, 3*mib+7), []byte("small"), randomBytes(t, 2*mib+mib/2)}
	readers := make([]io.Reader, len(parts))
	for i, p := range parts {
		readers[i] = bytes.NewReader(p)
	}
	socket := &recordingStreamSocket{}

	if _, err := copyNonTTYStdin(socket, io.MultiReader(readers...)); err != nil {
		t.Fatalf("copyNonTTYStdin() error = %v", err)
	}
	if !bytes.Equal(reassembleStdin(t, socket.frames), bytes.Join(parts, nil)) {
		t.Fatal("reassembled stdin differs from input")
	}
}

type failingStreamSocket struct {
	recordingStreamSocket
	failAfter int
}

func (w *failingStreamSocket) WriteStream(stream StreamID, data []byte) error {
	if stream == StreamStdin && len(w.frames) == w.failAfter {
		return io.ErrClosedPipe
	}

	return w.recordingStreamSocket.WriteStream(stream, data)
}

func TestStreamWriterReportsBytesWrittenBeforeFailure(t *testing.T) {
	socket := &failingStreamSocket{failAfter: 2}
	w := &streamWriter{ws: socket, streamID: StreamStdin}

	n, err := w.Write(make([]byte, 3*stdinChunkSize))
	if err != io.ErrClosedPipe {
		t.Fatalf("Write() error = %v, want %v", err, io.ErrClosedPipe)
	}
	if n != 2*stdinChunkSize {
		t.Fatalf("Write() = %d, want %d", n, 2*stdinChunkSize)
	}
}

// recordMessages starts a WebSocket server that records each binary message
// until the client closes, and returns a connected adapter and the messages.
func recordMessages(t *testing.T, isPTY bool, pool websocket.BufferPool) (*wsAdapter, func() [][]byte) {
	t.Helper()
	done := make(chan [][]byte, 1)
	server := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		conn, err := (&websocket.Upgrader{}).Upgrade(w, r, nil)
		if err != nil {
			done <- nil
			return
		}
		defer conn.Close()
		var msgs [][]byte
		for {
			_, data, err := conn.ReadMessage()
			if err != nil {
				done <- msgs
				return
			}
			msgs = append(msgs, data)
		}
	}))
	t.Cleanup(server.Close)
	dialer := *websocket.DefaultDialer
	dialer.WriteBufferPool = pool
	dialer.WriteBufferSize = 1024 * 1024 // as the exec dialer sets it
	conn, resp, err := dialer.Dial("ws"+strings.TrimPrefix(server.URL, "http"), nil)
	if resp != nil {
		defer resp.Body.Close()
	}
	if err != nil {
		t.Fatal(err)
	}
	a := newWSAdapter(conn, isPTY)

	return a, func() [][]byte {
		a.Close()
		return <-done
	}
}

func TestNonTTYStdinOverWebSocketIsChunked(t *testing.T) {
	a, finish := recordMessages(t, false, nil)
	input := randomBytes(t, 17*mib)

	if _, err := copyNonTTYStdin(a, bytes.NewReader(input)); err != nil {
		t.Fatalf("copyNonTTYStdin() error = %v", err)
	}
	msgs := finish()

	frames := make([]recordedStreamFrame, len(msgs))
	for i, m := range msgs {
		frames[i] = recordedStreamFrame{stream: StreamID(m[0]), data: m[1:]}
	}
	if len(frames) != 35 {
		t.Fatalf("got %d messages, want 34 stdin chunks and EOF", len(frames))
	}
	if !bytes.Equal(reassembleStdin(t, frames), input) {
		t.Fatal("reassembled stdin differs from input")
	}
}

func TestTTYStdinOverWebSocketIsChunkedUnframed(t *testing.T) {
	a, finish := recordMessages(t, true, nil)
	input := randomBytes(t, 17*mib+5)

	n, err := a.Write(input)
	if err != nil || n != len(input) {
		t.Fatalf("Write() = %d, %v; want %d, nil", n, err, len(input))
	}
	msgs := finish()

	if len(msgs) != 35 {
		t.Fatalf("got %d messages, want 35", len(msgs))
	}
	for i, m := range msgs {
		if len(m) > stdinChunkSize {
			t.Fatalf("message %d carries %d bytes, more than %d", i, len(m), stdinChunkSize)
		}
	}
	if !bytes.Equal(bytes.Join(msgs, nil), input) {
		t.Fatal("TTY stdin differs from input")
	}
}
