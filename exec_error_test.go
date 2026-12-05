package sprites

import (
	"context"
	"errors"
	"io"
	"net/http"
	"net/http/httptest"
	"strings"
	"testing"
	"time"

	"github.com/gorilla/websocket"
)

// execAgainst runs one exec against a fake server that upgrades with
// upgradeHeader, then does whatever serve does with the connection.
func execAgainst(t *testing.T, upgradeHeader http.Header, serve func(*websocket.Conn)) error {
	t.Helper()
	server := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		conn, err := (&websocket.Upgrader{}).Upgrade(w, r, upgradeHeader)
		if err != nil {
			return
		}
		defer conn.Close()
		serve(conn)
	}))
	defer server.Close()

	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
	defer cancel()
	req, err := http.NewRequestWithContext(ctx, http.MethodGet, "ws"+strings.TrimPrefix(server.URL, "http"), nil)
	if err != nil {
		t.Fatalf("NewRequestWithContext() error = %v", err)
	}
	stdinReader, stdinWriter := io.Pipe()
	defer stdinReader.Close()
	defer stdinWriter.Close()

	wsCmd := newWSCmdContext(ctx, req, "true")
	wsCmd.Stdin = stdinReader
	if err := wsCmd.Start(); err != nil {
		t.Fatalf("wsCmd.Start() error = %v", err)
	}
	cmd := &Cmd{started: true, wsCmd: wsCmd}
	err = cmd.Wait()
	_ = stdinWriter.Close()

	return err
}

func closeWith(code int, reason string) func(*websocket.Conn) {
	return func(conn *websocket.Conn) {
		_ = conn.WriteControl(websocket.CloseMessage,
			websocket.FormatCloseMessage(code, reason), time.Now().Add(time.Second))
	}
}

// The shape of the S2 failures in superfly/sprites-go#69: the upgrade
// succeeds, the server says which session it is, then closes with 1011.
// Both correlators must reach the caller, and the close must still unwrap.
func TestExecCloseAfterUpgradeCarriesRequestAndSessionID(t *testing.T) {
	const requestID = "01M19T3EMF8NHCPCPR0YN9ZRYW-lax"
	err := execAgainst(t, http.Header{"Fly-Request-Id": {requestID}}, func(conn *websocket.Conn) {
		_ = conn.WriteJSON(map[string]string{"type": "session_info", "session_id": "sess-123"})
		closeWith(websocket.CloseInternalServerErr, "not_found")(conn)
	})

	var execErr *ExecError
	if !errors.As(err, &execErr) {
		t.Fatalf("Wait() error = %v (%T), want *ExecError", err, err)
	}
	if execErr.RequestID != requestID || execErr.SessionID != "sess-123" {
		t.Errorf("correlators = %q / %q", execErr.RequestID, execErr.SessionID)
	}
	var closeErr *websocket.CloseError
	if !errors.As(err, &closeErr) || closeErr.Code != websocket.CloseInternalServerErr || closeErr.Text != "not_found" {
		t.Fatalf("Wait() error does not unwrap to the 1011 close: %v", err)
	}
	want := "websocket: close 1011 (internal server error): not_found\nfly-request-id: " + requestID + "\nsession-id: sess-123"
	if err.Error() != want {
		t.Errorf("Error() =\n%s\nwant\n%s", err.Error(), want)
	}
}

// A request ID alone is still attached when no session_info arrived.
func TestExecCloseWithoutSessionInfoStillCarriesTheRequestID(t *testing.T) {
	err := execAgainst(t, http.Header{"Fly-Request-Id": {"01M19T3EMF8NHCPCPR0YN9ZRYX-ord"}},
		closeWith(websocket.CloseInternalServerErr, "internal_error"))
	if !strings.HasSuffix(err.Error(), "\nfly-request-id: 01M19T3EMF8NHCPCPR0YN9ZRYX-ord") ||
		strings.Contains(err.Error(), "session-id:") {
		t.Errorf("Error() = %q", err.Error())
	}
}

// With nothing to add, an error's identity and text are exactly as before.
func TestExecErrorWithoutCorrelatorsIsUnchanged(t *testing.T) {
	err := execAgainst(t, nil, closeWith(websocket.CloseInternalServerErr, "transport interrupted"))
	var execErr *ExecError
	if errors.As(err, &execErr) {
		t.Fatalf("wrapped with no correlators: %v", err)
	}
	if _, ok := err.(*websocket.CloseError); !ok {
		t.Fatalf("Wait() error = %T, want the bare *websocket.CloseError", err)
	}
}

func TestCorrelateLeavesNormalClosureAndNilAlone(t *testing.T) {
	normal := &websocket.CloseError{Code: websocket.CloseNormalClosure}
	if got := correlate(normal, "id", "sess"); got != error(normal) {
		t.Errorf("normal closure was wrapped: %v", got)
	}
	if correlate(nil, "id", "sess") != nil {
		t.Error("nil was wrapped")
	}
	once := correlate(errors.New("boom"), "id", "sess")
	if correlate(once, "id", "sess") != once {
		t.Error("an already-correlated error was wrapped twice")
	}
}
