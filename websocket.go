package sprites

import (
	"context"
	"errors"
	"io"
	"net/http"
	"net/url"
	"sync/atomic"
	"time"

	"github.com/coder/websocket"
)

const (
	wsDialTimeout  = 30 * time.Second
	wsPingInterval = 15 * time.Second
	wsPongWait     = 30 * time.Second
	wsWriteWait    = 10 * time.Second
)

// dialWebSocket opens a WebSocket to path on the API, and returns it with the
// upgrade's request ID. A refused upgrade returns an *Error.
func (c *Client) dialWebSocket(ctx context.Context, path string, query url.Values, opts []Option) (*websocket.Conn, string, error) {
	ctx, cancel := context.WithTimeout(ctx, wsDialTimeout)
	defer cancel()
	cfg := c.config.with(opts)
	target := cfg.baseURL + path
	if len(query) > 0 {
		target += "?" + query.Encode()
	}

	header := cfg.requestHeader([]string{"bearerAuth"})
	conn, resp, err := websocket.Dial(ctx, target, &websocket.DialOptions{
		HTTPClient: cfg.client(),
		HTTPHeader: header,
	})
	if err != nil {
		if resp != nil && resp.StatusCode != http.StatusSwitchingProtocols {
			body, _ := io.ReadAll(io.LimitReader(resp.Body, maxErrorBody))
			return nil, "", newError(resp, redact(body, header, cfg), nil)
		}
		return nil, "", err
	}
	return conn, resp.Header.Get("X-Request-Id"), nil
}

// keepAlive pings conn until done is closed. If a pong is late, it sets lost
// and closes conn, unless busy is set. Pongs are only read between writes.
func keepAlive(conn *websocket.Conn, done <-chan struct{}, lost, busy *atomic.Bool) {
	ticker := time.NewTicker(wsPingInterval)
	defer ticker.Stop()
	for {
		select {
		case <-done:
			return
		case <-ticker.C:
			ctx, cancel := context.WithTimeout(context.Background(), wsPongWait)
			err := conn.Ping(ctx)
			cancel()
			if errors.Is(err, context.DeadlineExceeded) && busy.Load() {
				continue
			}
			if err != nil {
				select {
				case <-done:
				default:
					lost.Store(true)
					conn.CloseNow()
				}
				return
			}
		}
	}
}

// writeMessage writes one message to conn, giving up after wsWriteWait.
func writeMessage(conn *websocket.Conn, typ websocket.MessageType, data []byte) error {
	ctx, cancel := context.WithTimeout(context.Background(), wsWriteWait)
	defer cancel()
	return conn.Write(ctx, typ, data)
}

// retryableDial reports whether a failed dial or a dropped session should be
// retried: after a connection failure, a server error, or a going away,
// restart, or try again later close.
func retryableDial(ctx context.Context, err error) bool {
	var apiErr *Error
	switch status := websocket.CloseStatus(err); {
	case ctx.Err() != nil, errors.Is(err, websocket.ErrMessageTooBig):
		return false
	case status == websocket.StatusGoingAway,
		status == websocket.StatusServiceRestart,
		status == websocket.StatusTryAgainLater:
		return true
	case status != -1:
		return false
	case errors.As(err, &apiErr):
		return apiErr.StatusCode >= 500
	}
	return true
}
