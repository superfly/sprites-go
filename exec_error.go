package sprites

import (
	"errors"
	"strings"

	"github.com/gorilla/websocket"
)

// ExecError is an exec that ended abnormally after its WebSocket was
// established -- most often a server close such as
//
//	websocket: close 1011 (internal server error): not_found
//
// -- together with what is needed to find it on the server side.
//
// Before this, such an error reached callers with no request ID and no
// session ID, so it could not be found in sprites-api or fly-proxy logs. The
// request ID was in the upgrade response and was dropped once the upgrade
// succeeded; only a failed dial kept it (see commandConnectionError). See
// superfly/sprites-go#69.
//
// It wraps the original error, so errors.As still finds a
// *websocket.CloseError and errors.Is behaves as before. The text is the
// original error's, followed by one line per correlator that is known, in the
// same "fly-request-id: <id>" form withRequestID and StatusError use.
type ExecError struct {
	Err error
	// RequestID is the Fly-Request-Id of this exec's own WebSocket upgrade.
	// Empty when the exec ran over a pooled control connection, which has no
	// per-exec upgrade; SessionID is the per-exec correlator there.
	RequestID string
	// SessionID is the exec session ID from the server's session_info
	// message, when one arrived before the failure.
	SessionID string
}

func (e *ExecError) Error() string {
	var b strings.Builder
	b.WriteString(e.Err.Error())
	if e.RequestID != "" {
		b.WriteString("\nfly-request-id: ")
		b.WriteString(e.RequestID)
	}
	if e.SessionID != "" {
		b.WriteString("\nsession-id: ")
		b.WriteString(e.SessionID)
	}

	return b.String()
}

func (e *ExecError) Unwrap() error { return e.Err }

// correlate attaches the exec's correlators to an error that ended it.
//
// A normal closure is not an error anyone needs to look up, and its identity
// and text are left exactly as they were. So is an error with nothing to add,
// and one that already carries correlators.
func correlate(err error, requestID, sessionID string) error {
	if err == nil || (requestID == "" && sessionID == "") {
		return err
	}
	if websocket.IsCloseError(err, websocket.CloseNormalClosure) {
		return err
	}
	var already *ExecError
	if errors.As(err, &already) {
		return err
	}

	return &ExecError{Err: err, RequestID: requestID, SessionID: sessionID}
}
