package sprites

import (
	"context"
	"crypto/tls"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"log/slog"
	"net"
	"net/http"
	"os"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/gorilla/websocket"
	"golang.org/x/term"
)

// StreamID represents different stream types in the protocol
type StreamID byte

const (
	StreamStdin    StreamID = 0
	StreamStdout   StreamID = 1
	StreamStderr   StreamID = 2
	StreamExit     StreamID = 3
	StreamStdinEOF StreamID = 4
)

// stdinChunkSize is the most stdin bytes sent in one WebSocket message. The
// API closes the exec socket with 1009 when a message is too large: Sprites 1
// allows 16 MiB per message, and Sprites 2 allows 1 MiB per frame including
// the frame header. Half of the smaller limit leaves room for the StreamID
// byte and framing.
const stdinChunkSize = 512 * 1024

// writeChunks calls write once per stdinChunkSize piece of p, in order, and
// returns how many bytes of p were written before the first error. Each write
// blocks until its message is on the socket, which is the backpressure.
func writeChunks(p []byte, write func([]byte) error) (int, error) {
	written := 0
	for written < len(p) {
		end := min(written+stdinChunkSize, len(p))
		if err := write(p[written:end]); err != nil {
			return written, err
		}
		written = end
	}

	return written, nil
}

// WebSocket keepalive timeouts
const (
	wsPingInterval = 15 * time.Second // How often to send pings
	wsPongWait     = 45 * time.Second // Time allowed to read next pong (should be > ping interval)
	wsWriteWait    = 10 * time.Second // Time allowed to write a message
)

// connectTimeout bounds reaching the server, so that an unreachable one is
// reported well before startHandshakeTimeout.
const connectTimeout = 30 * time.Second

// How long a command's connection may take in all. These are variables so tests
// need not wait for them.
var (
	// A new command starts its sprite if it is not running. One that has not
	// been used in a long time is rebuilt from its stored data first, for which
	// the API allows five minutes.
	startHandshakeTimeout = 5 * time.Minute

	// A session to attach to is in a sprite that is already running. Callers
	// retry after a dropped connection, so a stalled attempt must end soon.
	attachHandshakeTimeout = 30 * time.Second
)

// ControlMessage represents control messages sent over the WebSocket
type ControlMessage struct {
	Type   string `json:"type"`
	Cols   uint16 `json:"cols,omitempty"`
	Rows   uint16 `json:"rows,omitempty"`
	Signal string `json:"signal,omitempty"`
}

// wsCmd represents a remote command execution via WebSocket
type wsCmd struct {
	Path           string
	Args           []string
	Request        *http.Request
	Stdin          io.Reader
	Stdout, Stderr io.Writer
	Env            []string
	Dir            string
	Tty            bool

	ctx          context.Context
	conn         *websocket.Conn
	adapter      *wsAdapter
	startChan    chan error
	doneChan     chan struct{}
	readErr      error           // underlying WebSocket read error, if the connection was interrupted
	capabilities map[string]bool // Server capabilities from X-Sprite-Capabilities header

	// runIO sets these while ExitCode and SessionID may be read from other
	// goroutines, such as after Wait returned because the context ended.
	stateMu      sync.Mutex
	receivedExit bool   // true if we received an exit code from server
	exitCode     int    // the exit code, when receivedExit is true
	sessionID    string // Session ID from session_info message
	requestID    string // Fly-Request-Id of this exec's own WebSocket upgrade, if it had one

	// IsAttach indicates this is attaching to an existing session.
	// When true and using control, the client waits for session_info to determine TTY mode.
	// When true and not using control, the caller's Tty is used and session_info is consumed in runIO.
	IsAttach bool

	// AttachSessionID is the session ID to attach to (for control connections)
	AttachSessionID string

	// OutputOffset is the number of non-TTY output payload bytes already delivered.
	OutputOffset *int64

	// TextMessageHandler is called when text messages are received over the WebSocket
	TextMessageHandler func([]byte)

	// existingConn allows reusing an existing WebSocket connection (for control connections)
	existingConn *websocket.Conn
	// usingControl indicates if this is using a control connection
	usingControl bool
	// controlConn is the control connection wrapper (for reading from readCh)
	controlConn *controlConn

	// dialContext, when set, is used as the gorilla dialer's NetDialContext.
	dialContext func(ctx context.Context, network, addr string) (net.Conn, error)
}

// wsAdapter wraps a WebSocket connection for terminal communication
type wsAdapter struct {
	conn       *websocket.Conn
	isPTY      bool
	writerDone chan struct{}
	writeChan  chan writeRequest
	done       chan struct{}
}

// writeRequest represents a pending write to the WebSocket
type writeRequest struct {
	messageType int
	data        []byte
	result      chan error
}

// newWSCmd creates a new WebSocket command
func newWSCmd(req *http.Request, name string, arg ...string) *wsCmd {
	if req == nil {
		panic("sprites: newWSCmd called with nil request")
	}

	return &wsCmd{
		Path:      name,
		Args:      append([]string{name}, arg...),
		Request:   req,
		ctx:       context.Background(),
		startChan: make(chan error, 1),
		doneChan:  make(chan struct{}),
	}
}

// newWSCmdContext is like newWSCmd but includes a context
func newWSCmdContext(ctx context.Context, req *http.Request, name string, arg ...string) *wsCmd {
	if ctx == nil {
		panic("sprites: newWSCmdContext called with nil context")
	}
	c := newWSCmd(req, name, arg...)
	c.ctx = ctx

	return c
}

// Run starts the command and waits for it to complete
func (c *wsCmd) Run() error {
	if err := c.Start(); err != nil {
		return err
	}

	return c.Wait()
}

// Start begins the WebSocket connection and I/O loop
func (c *wsCmd) Start() error {
	go c.start()
	select {
	case err := <-c.startChan:
		return err
	case <-c.ctx.Done():
		return c.ctx.Err()
	}
}

func (c *wsCmd) start() {
	defer close(c.doneChan)

	var conn *websocket.Conn
	var resp *http.Response
	var err error

	// Use existing connection if provided (for control connections)
	if c.existingConn != nil {
		conn = c.existingConn

		// Send operation start message for control connections
		if c.usingControl {
			// Build args map using strings to match server url.Values conversion
			args := map[string]interface{}{}
			if len(c.Args) > 0 {
				arr := make([]interface{}, len(c.Args))
				for i, v := range c.Args {
					arr[i] = v
				}
				args["cmd"] = arr
				args["path"] = c.Path
			}
			if len(c.Env) > 0 {
				env := make([]interface{}, len(c.Env))
				for i, v := range c.Env {
					env[i] = v
				}
				args["env"] = env
			}
			if c.Dir != "" {
				args["dir"] = c.Dir
			}
			if c.Tty {
				args["tty"] = "true"
			}
			if c.Stdin != nil {
				args["stdin"] = "true"
			}
			// For attach operations, include the session ID
			if c.AttachSessionID != "" {
				args["id"] = c.AttachSessionID
			}
			if c.OutputOffset != nil {
				args["output_offset"] = strconv.FormatInt(*c.OutputOffset, 10)
			}
			// Construct control envelope
			env := map[string]interface{}{
				"type": "op.start",
				"op":   "exec",
				"args": args,
			}
			b, err := json.Marshal(env)
			if err != nil {
				c.startChan <- fmt.Errorf("failed to marshal operation start message: %w", err)
				return
			}
			payload := append([]byte("control:"), b...)
			dbg("sprites: sending control op.start", "args_len", len(b))
			if err := conn.WriteMessage(websocket.TextMessage, payload); err != nil {
				c.startChan <- fmt.Errorf("failed to send operation start message: %w", err)
				return
			}
		}
	} else {
		// Dial new connection (legacy direct WebSocket path)
		dialer := *websocket.DefaultDialer
		dialer.HandshakeTimeout = startHandshakeTimeout
		if c.IsAttach {
			dialer.HandshakeTimeout = attachHandshakeTimeout
		}
		dialer.ReadBufferSize = 1024 * 1024
		dialer.WriteBufferSize = 1024 * 1024
		dialer.NetDialContext = (&net.Dialer{Timeout: connectTimeout}).DialContext
		if c.dialContext != nil {
			dialer.NetDialContext = c.dialContext
		}

		if c.Request.URL.Scheme == "wss" {
			dialer.TLSClientConfig = &tls.Config{}
		}
		conn, resp, err = dialer.DialContext(c.ctx, c.Request.URL.String(), c.Request.Header)
		if err != nil {
			c.startChan <- commandConnectionError("failed to connect", err, resp, c.Request.Header)

			return
		}
	}

	c.conn = conn

	// Keep the upgrade's request ID: an exec that fails after this point is
	// otherwise unfindable on the server side. See ExecError.
	if resp != nil {
		c.requestID = sanitizeConnectionDetail(resp.Header.Get("Fly-Request-Id"), c.Request.Header)
	}

	// Parse capabilities from response header
	c.capabilities = make(map[string]bool)
	if resp != nil {
		if caps := resp.Header.Get("X-Sprite-Capabilities"); caps != "" {
			for _, cap := range strings.Split(caps, ",") {
				c.capabilities[strings.TrimSpace(cap)] = true
			}
		}
	}

	// When attaching via control connection, wait for session_info to determine TTY mode.
	// When attaching via direct WebSocket (no control), skip the wait so we match legacy
	// behavior: use the caller's Tty and let runIO consume session_info in the read loop.
	if c.IsAttach && c.usingControl && c.controlConn != nil {
		if err := c.waitForSessionInfo(); err != nil {
			c.startChan <- fmt.Errorf("failed to get session info: %w", err)
			conn.Close()
			return
		}
	}

	c.adapter = newWSAdapter(conn, c.Tty)

	// Send initial resize message for TTY mode
	if c.Tty {
		var stdinFD int
		hasStdinFD := os.Stdin != nil
		if hasStdinFD {
			stdinFD = int(os.Stdin.Fd())
		}
		go func() {
			timer := time.NewTimer(10 * time.Millisecond)
			defer timer.Stop()

			select {
			case <-timer.C:
				if hasStdinFD && term.IsTerminal(stdinFD) {
					if width, height, err := term.GetSize(stdinFD); err == nil {
						_ = c.Resize(uint16(width), uint16(height))
					}
				}
			case <-c.doneChan:
			case <-c.ctx.Done():
			}
		}()
	}

	c.startChan <- nil
	c.runIO()

	// For control connections, consume the operation completion message
	// This is sent by the wss.Conn layer after the operation completes
	// We need to read it to keep the connection clean for the next operation
	if c.usingControl && c.controlConn != nil {
		// Read from readCh (fed by readLoop)
		select {
		case <-c.controlConn.readCh:
			// Consume and discard the completion message
		case <-c.ctx.Done():
			// Context cancelled, don't wait
		case <-time.After(100 * time.Millisecond):
			// Timeout - completion message may have already been consumed
		}
	}
}

// waitForSessionInfo reads messages until it receives the session_info message,
// then sets the Tty field based on the session's TTY mode.
func (c *wsCmd) waitForSessionInfo() error {
	dbg("sprites: waitForSessionInfo starting", "usingControl", c.usingControl)
	// Set a timeout for receiving session_info
	ctx, cancel := context.WithTimeout(c.ctx, 30*time.Second)
	defer cancel()

	// For non-control connections, also set read deadline on the websocket
	if !c.usingControl {
		c.conn.SetReadDeadline(time.Now().Add(30 * time.Second))
		defer c.conn.SetReadDeadline(time.Time{})
	}

	for {
		var msgType int
		var data []byte
		var err error

		if c.usingControl && c.controlConn != nil {
			// For control connections, read from readCh (the readLoop feeds it)
			select {
			case msg := <-c.controlConn.readCh:
				msgType = msg.MessageType
				data = msg.Data
			case <-ctx.Done():
				dbg("sprites: waitForSessionInfo timeout (no session_info received)")
				return fmt.Errorf("timeout waiting for session_info")
			}
		} else {
			// Direct websocket read
			msgType, data, err = c.conn.ReadMessage()
			if err != nil {
				return fmt.Errorf("reading session info: %w", err)
			}
		}

		if msgType == websocket.TextMessage {
			dbg("sprites: waitForSessionInfo received text", "data", string(data))
			var info struct {
				Type      string `json:"type"`
				TTY       bool   `json:"tty"`
				SessionID string `json:"session_id"`
				Error     string `json:"error"`
			}
			if err := json.Unmarshal(data, &info); err == nil {
				if info.Type == "error" {
					if info.Error == "" {
						info.Error = "exec attach failed"
					}

					return errors.New(info.Error)
				}
				if info.Type == "session_info" {
					dbg("sprites: waitForSessionInfo got session_info", "tty", info.TTY, "session_id", info.SessionID)
					c.Tty = info.TTY
					c.setSessionID(info.SessionID)
					// Call text handler if set
					if c.TextMessageHandler != nil {
						c.TextMessageHandler(data)
					}

					return nil
				}
			}
			// Pass other text messages to handler
			if c.TextMessageHandler != nil {
				c.TextMessageHandler(data)
			}
		} else {
			dbg("sprites: waitForSessionInfo received binary", "len", len(data))
		}
		// Binary messages during this phase are historical output that will be
		// replayed; we need the session_info first to know how to parse them
	}
}

// Wait waits for the command to finish
func (c *wsCmd) Wait() error {
	select {
	case <-c.doneChan:
		return correlate(c.readErr, c.requestID, c.SessionID())
	case <-c.ctx.Done():
		return c.ctx.Err()
	}
}

// readMessage reads the next WebSocket message
// For control connections, reads from the readCh (fed by readLoop)
// For direct connections, reads directly from the WebSocket
func (c *wsCmd) readMessage() (messageType int, data []byte, err error) {
	if c.usingControl && c.controlConn != nil {
		// Read from the control connection's read channel
		select {
		case msg := <-c.controlConn.readCh:
			return msg.MessageType, msg.Data, nil
		case <-c.ctx.Done():
			return 0, nil, c.ctx.Err()
		}
	}
	// Direct WebSocket read
	return c.conn.ReadMessage()
}

func (c *wsCmd) runIO() {
	adapter := c.adapter
	conn := c.conn
	if adapter == nil || conn == nil {
		return
	}
	defer c.Close()

	// Set up WebSocket keepalive - reset read deadline when we receive a pong
	conn.SetReadDeadline(time.Now().Add(wsPongWait))
	conn.SetPongHandler(func(string) error {
		slog.Default().Debug("ws pong received, resetting deadline", "deadline", time.Now().Add(wsPongWait))
		conn.SetReadDeadline(time.Now().Add(wsPongWait))
		return nil
	})
	// Also set ping handler to reset deadline (some servers send pings too)
	conn.SetPingHandler(func(string) error {
		slog.Default().Debug("ws ping received, resetting deadline", "deadline", time.Now().Add(wsPongWait))
		conn.SetReadDeadline(time.Now().Add(wsPongWait))
		return nil
	})

	stdout := c.Stdout
	stderr := c.Stderr
	if stdout == nil {
		stdout = os.Stdout
	}
	if stderr == nil {
		stderr = os.Stderr
	}

	if c.Tty {
		// PTY mode - handle raw I/O
		// Use a buffered pipeline so keystrokes are captured immediately
		// from stdin regardless of WebSocket write latency.
		if c.Stdin != nil {
			stdinBuf := make(chan []byte, 32)
			// Reader: stdin → channel (captures keystrokes immediately)
			go func() {
				defer close(stdinBuf)
				buf := make([]byte, 32*1024)
				for {
					n, err := c.Stdin.Read(buf)
					if n > 0 {
						data := make([]byte, n)
						copy(data, buf[:n])
						select {
						case stdinBuf <- data:
						case <-adapter.done:
							return
						}
					}
					if err != nil {
						return
					}
				}
			}()
			// Writer: channel → WebSocket adapter
			go func() {
				for data := range stdinBuf {
					adapter.Write(data)
				}
			}()
		}

		for {
			messageType, data, err := c.readMessage()
			if err != nil {
				c.readErr = err
				slog.Default().Debug("ws read error", "error", err, "errorType", fmt.Sprintf("%T", err))
				adapter.Close()

				return
			}
			// Reset read deadline on any successful read
			conn.SetReadDeadline(time.Now().Add(wsPongWait))
			switch messageType {
			case websocket.BinaryMessage:
				stdout.Write(data)
			case websocket.TextMessage:
				// Check for control messages on control connections
				if len(data) >= len("control:") && string(data[:len("control:")]) == "control:" {
					dbg("sprites: pty received control message", "data", string(data))
					continue
				}
				// Parse message type
				var msg struct {
					Type      string `json:"type"`
					SessionID string `json:"session_id,omitempty"`
					ExitCode  int    `json:"exit_code,omitempty"`
				}
				if json.Unmarshal(data, &msg) == nil {
					dbg("sprites: pty received text message", "type", msg.Type, "data", string(data))
					switch msg.Type {
					case "session_info":
						c.setSessionID(msg.SessionID)
					case "exit":
						dbg("sprites: pty exit", "code", msg.ExitCode)
						// Call handler first so CLI can detect clean exit
						if c.TextMessageHandler != nil {
							c.TextMessageHandler(data)
						}
						c.recordExit(msg.ExitCode)
						adapter.Close()

						return
					}
				} else {
					dbg("sprites: pty received non-json text message", "data", string(data))
				}
				// Handle text messages (e.g., port notifications)
				if c.TextMessageHandler != nil {
					c.TextMessageHandler(data)
				}
			}
		}
	}

	// Non-PTY mode - handle stream-based I/O
	if c.Stdin != nil {
		go func() {
			n, err := copyNonTTYStdin(adapter, c.Stdin)
			if err != nil {
				dbg("sprites: failed to send stdin", "n", n, "error", err)
				return
			}
			dbg("sprites: sent stdin bytes", "n", n, "control", c.usingControl)
		}()
	} else if !c.usingControl || c.controlConn == nil {
		// For legacy direct connections, send EOF immediately if no stdin is provided
		go func() {
			adapter.WriteStream(StreamStdinEOF, []byte{})
		}()
	}

	for {
		messageType, data, err := c.readMessage()
		if err != nil {
			c.readErr = err
			adapter.Close()
			return
		}
		// Reset read deadline on any successful read
		conn.SetReadDeadline(time.Now().Add(wsPongWait))
		switch messageType {
		case websocket.TextMessage:
			// Ignore server control frames
			if len(data) >= len("control:") && string(data[:len("control:")]) == "control:" {
				dbg("sprites: non-pty received control message", "data", string(data))
				continue
			}
			// Parse message type
			var msg struct {
				Type      string `json:"type"`
				SessionID string `json:"session_id,omitempty"`
				ExitCode  int    `json:"exit_code,omitempty"`
				Error     string `json:"error,omitempty"`
			}
			if json.Unmarshal(data, &msg) == nil {
				dbg("sprites: non-pty received text message", "type", msg.Type, "data", string(data))
				switch msg.Type {
				case "session_info":
					c.setSessionID(msg.SessionID)
				case "exit":
					dbg("sprites: non-pty exit", "code", msg.ExitCode)
					// Call handler first so CLI can detect clean exit
					if c.TextMessageHandler != nil {
						c.TextMessageHandler(data)
					}
					c.recordExit(msg.ExitCode)
					adapter.Close()

					return
				case "error":
					if c.TextMessageHandler != nil {
						c.TextMessageHandler(data)
					}
					if msg.Error == "" {
						msg.Error = "exec failed"
					}
					c.readErr = errors.New(msg.Error)
					adapter.Close()

					return
				}
			} else {
				dbg("sprites: non-pty received non-json text message", "data", string(data))
			}
			// Handle text messages (e.g., port notifications)
			if c.TextMessageHandler != nil {
				c.TextMessageHandler(data)
			}
		case websocket.BinaryMessage:
			if len(data) == 0 {
				continue
			}
			stream := StreamID(data[0])
			payload := data[1:]
			switch stream {
			case StreamStdout:
				stdout.Write(payload)
			case StreamStderr:
				stderr.Write(payload)
			case StreamExit:
				// An exit frame without a code means 0.
				code := 0
				if len(payload) > 0 {
					code = int(payload[0])
					dbg("sprites: observed exit", "code", code)
				}
				c.recordExit(code)
				adapter.Close()

				return
			}
		}
	}
}

// ExitCode returns the exit code, or -1 if we never received one from the server
func (c *wsCmd) ExitCode() int {
	c.stateMu.Lock()
	defer c.stateMu.Unlock()

	if !c.receivedExit {
		return -1
	}

	return c.exitCode
}

// recordExit stores the exit code the server reported, for ExitCode.
func (c *wsCmd) recordExit(code int) {
	c.stateMu.Lock()
	defer c.stateMu.Unlock()

	c.receivedExit = true
	c.exitCode = code
}

// IsDone reports whether the command has finished
func (c *wsCmd) IsDone() bool {
	select {
	case <-c.doneChan:
		return true
	default:
		return false
	}
}

// Close gracefully closes the WebSocket connection
func (c *wsCmd) Close() error {
	if c.conn != nil {
		deadline := time.Now().Add(time.Second)
		// WriteControl takes its own deadline. SetWriteDeadline races with writeLoop.
		c.conn.WriteControl(websocket.CloseMessage,
			websocket.FormatCloseMessage(websocket.CloseNormalClosure, ""),
			deadline)
		c.conn.Close()
	}

	return nil
}

// Resize sends a resize control message (PTY mode)
func (c *wsCmd) Resize(width, height uint16) error {
	if !c.Tty || c.adapter == nil {
		return nil
	}
	msg := &ControlMessage{Type: "resize", Cols: width, Rows: height}

	return c.adapter.WriteControl(msg)
}

// Signal sends a signal to the remote process
func (c *wsCmd) Signal(signal string) error {
	if c.adapter == nil {
		return errors.New("websocket not connected")
	}
	msg := &ControlMessage{Type: "signal", Signal: signal}

	return c.adapter.WriteControl(msg)
}

// HasCapability returns true if the server advertised the given capability
func (c *wsCmd) HasCapability(cap string) bool {
	if c.capabilities == nil {
		return false
	}

	return c.capabilities[cap]
}

// SessionID returns the session ID from the session_info message
func (c *wsCmd) SessionID() string {
	c.stateMu.Lock()
	defer c.stateMu.Unlock()

	return c.sessionID
}

// setSessionID stores the session ID from a session_info message, ignoring
// an empty one.
func (c *wsCmd) setSessionID(id string) {
	if id == "" {
		return
	}

	c.stateMu.Lock()
	defer c.stateMu.Unlock()

	c.sessionID = id
}

// newWSAdapter creates a new WebSocket adapter
func newWSAdapter(conn *websocket.Conn, isPTY bool) *wsAdapter {
	a := &wsAdapter{
		conn:       conn,
		isPTY:      isPTY,
		writeChan:  make(chan writeRequest),
		writerDone: make(chan struct{}),
		done:       make(chan struct{}),
	}
	go a.writeLoop()

	return a
}

func (a *wsAdapter) writeLoop() {
	defer close(a.writerDone)
	ticker := time.NewTicker(wsPingInterval)
	defer ticker.Stop()

	for {
		select {
		case req := <-a.writeChan:
			err := a.conn.WriteMessage(req.messageType, req.data)
			if req.result != nil {
				req.result <- err
			}
		case <-ticker.C:
			// Send ping to keep connection alive
			slog.Default().Debug("ws sending ping")
			if err := a.conn.WriteControl(websocket.PingMessage, []byte{}, time.Now().Add(wsWriteWait)); err != nil {
				// Ping failed, connection is likely dead - close and exit
				slog.Default().Debug("ws ping send failed", "error", err)
				a.conn.Close()
				return
			}
		case <-a.done:
			return
		}
	}
}

// WriteRaw writes raw bytes to the WebSocket
func (a *wsAdapter) WriteRaw(data []byte) error {
	return a.writeMessage(websocket.BinaryMessage, data)
}

// WriteControl sends a control message as a JSON text frame
func (a *wsAdapter) WriteControl(msg *ControlMessage) error {
	data, err := json.Marshal(msg)
	if err != nil {
		return err
	}

	return a.writeMessage(websocket.TextMessage, data)
}

func (a *wsAdapter) writeMessage(messageType int, data []byte) error {
	result := make(chan error, 1)
	select {
	case a.writeChan <- writeRequest{messageType: messageType, data: data, result: result}:
		// The unbuffered handoff guarantees the writer owns this request.
		// Even if Close races with the write, the writer returns its result.
		return <-result
	case <-a.writerDone:
		return errors.New("adapter closed")
	case <-a.done:
		return errors.New("adapter closed")
	}
}

// WriteStream writes data with a stream ID prefix (non-PTY mode)
func (a *wsAdapter) WriteStream(stream StreamID, data []byte) error {
	if a.isPTY {
		return a.WriteRaw(data)
	}
	msg := make([]byte, len(data)+1)
	msg[0] = byte(stream)
	copy(msg[1:], data)

	return a.WriteRaw(msg)
}

// Write implements io.Writer for PTY mode, one message per stdinChunkSize piece
func (a *wsAdapter) Write(p []byte) (int, error) {
	if !a.isPTY {
		return 0, errors.New("Write only supported in PTY mode")
	}

	return writeChunks(p, a.WriteRaw)
}

// Close shuts down the write loop and WebSocket connection
func (a *wsAdapter) Close() error {
	close(a.done)
	return a.conn.Close()
}

type streamSocket interface {
	WriteStream(StreamID, []byte) error
}

func copyNonTTYStdin(ws streamSocket, stdin io.Reader) (int64, error) {
	stdinWriter := &streamWriter{ws: ws, streamID: StreamStdin}
	n, copyErr := io.Copy(stdinWriter, stdin)
	// A read-side failure should not leave the remote process waiting for stdin.
	eofErr := ws.WriteStream(StreamStdinEOF, nil)
	if copyErr != nil {
		return n, copyErr
	}

	return n, eofErr
}

// streamWriter writes to a specific stream via the adapter
type streamWriter struct {
	ws       streamSocket
	streamID StreamID
}

// Write sends p as one stream message per stdinChunkSize piece. Readers such
// as bytes.Reader hand io.Copy their whole contents in a single Write.
func (w *streamWriter) Write(p []byte) (int, error) {
	return writeChunks(p, func(chunk []byte) error {
		return w.ws.WriteStream(w.streamID, chunk)
	})
}
