package sprites

import (
	"bytes"
	"context"
	"encoding/base64"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net/url"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"github.com/cenkalti/backoff/v5"
	"github.com/coder/websocket"
)

const (
	frameStdin    = 0
	frameStdout   = 1
	frameStderr   = 2
	frameExit     = 3
	frameStdinEOF = 4

	execReadLimit      = 2 << 20
	execReattaches     = 5
	execInitialBackoff = time.Second
	execMaxBackoff     = 16 * time.Second
	execKillWait       = 5 * time.Second
)

type ExecAPI interface {
	ExecSessionAPI
	Command(sprite, name string, arg ...string) *Cmd
	Attach(sprite, sessionID string) *Cmd
}

var _ ExecAPI = (*ExecService)(nil)

// ExitError reports a nonzero exit status.
type ExitError struct {
	Code int

	// Stderr holds the command's stderr if Output collected it.
	Stderr []byte
}

func (e *ExitError) Error() string { return "exit status " + strconv.Itoa(e.Code) }

// ExitCode returns the exit status.
func (e *ExitError) ExitCode() int { return e.Code }

// ExecError is a session that failed after its WebSocket opened, with the IDs
// that find it in the server's logs.
type ExecError struct {
	Err error

	// RequestID is the ID of the request that opened the WebSocket.
	RequestID string

	// SessionID is empty if the session failed before the Sprite reported it.
	SessionID string
}

// Error returns the cause, followed by the IDs that are known.
func (e *ExecError) Error() string {
	var ids []string
	if e.RequestID != "" {
		ids = append(ids, "request "+e.RequestID)
	}
	if e.SessionID != "" {
		ids = append(ids, "session "+e.SessionID)
	}
	if len(ids) == 0 {
		return e.Err.Error()
	}
	return e.Err.Error() + " [" + strings.Join(ids, ", ") + "]"
}

// Unwrap returns the cause.
func (e *ExecError) Unwrap() error { return e.Err }

// Command returns a Cmd that runs name with arg on sprite.
func (s *ExecService) Command(sprite, name string, arg ...string) *Cmd {
	cmd := &Cmd{Path: name, Args: append([]string{name}, arg...), exec: s, sprite: sprite}
	cmd.Cancel = func() error { return cmd.kill() }
	return cmd
}

// Attach returns a Cmd that joins the running session sessionID on sprite.
// Start it with Start or RunStreaming.
func (s *ExecService) Attach(sprite, sessionID string) *Cmd {
	cmd := &Cmd{exec: s, sprite: sprite, sessionID: sessionID}
	cmd.Cancel = func() error { return cmd.kill() }
	return cmd
}

// Cmd is a command to run on a Sprite.
//
// Run, Output, and CombinedOutput send the command in one request and wait for
// it.
//
// Start and RunStreaming open a WebSocket session. A session is required for
// stdin, tty, or signals. The WebSocket reattaches if the connection drops.
type Cmd struct {
	// Path is the program to run. Args holds its arguments, starting with Path.
	// Both are empty for a Cmd from Attach.
	Path string
	Args []string

	// Env holds KEY=value pairs added to the environment.
	Env []string

	// Dir is the working directory. If empty, this is the Sprite's default dir.
	Dir string

	// User is the user to run as. If empty, this is the Sprite's default user.
	User string

	// TTY allocates a terminal. Rows and Cols set its initial size, if both are
	// positive. After Start, TTY reports whether the session has a terminal.
	TTY        bool
	Rows, Cols int

	// Stdin, Stdout, and Stderr are the command's streams. A nil Stdin sends
	// EOF immediately, unless TTY is set. A nil Stdout or Stderr discards
	// output. Stdout and Stderr are merged for TTY sessions.
	Stdin  io.Reader
	Stdout io.Writer
	Stderr io.Writer

	// Cancel is called when Start's context is done. By default it sends KILL.
	// Wait then gives the command five seconds to exit.
	Cancel func() error

	ctx       context.Context
	exec      *ExecService
	sprite    string
	sessionID string
	requestID string

	mu       sync.Mutex
	conn     *websocket.Conn
	alive    chan struct{}
	redialed chan struct{}
	lost     atomic.Bool
	busy     atomic.Bool
	canceled atomic.Bool
	offset   int64
	stdin    *io.PipeReader
	started  bool
	finished bool
	done     chan struct{}
	err      error
	closers  []io.Closer
	stop     context.CancelFunc
}

func (c *Cmd) String() string {
	if c.Path == "" {
		return c.sprite + ": session " + c.sessionID
	}
	return c.sprite + ": " + strings.Join(c.Args, " ")
}

// SessionID returns the session ID that Attach and Kill take. It is set once
// Start returns.
func (c *Cmd) SessionID() string {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.sessionID
}

// Run runs the command and waits for it to exit. The Sprite kills the command
// after timeout. A zero timeout means 30 seconds. A nonzero exit returns an
// *ExitError.
func (c *Cmd) Run(ctx context.Context, timeout time.Duration) error {
	switch {
	case c.started:
		return errors.New("sprites: already started")
	case c.Path == "":
		return errors.New("sprites: Run needs a command; use RunStreaming to attach")
	case c.Stdin != nil:
		return errors.New("sprites: Run sends no stdin; use RunStreaming")
	}
	c.started = true
	defer c.closeStreams()

	// text output would have bytes that are not valid UTF-8 replaced
	params := ExecRunParams{Argv: Some(c.Args), OutputEncoding: ExecRequestOutputEncodingBase64}
	if len(c.Env) > 0 {
		env := make(map[string]string, len(c.Env))
		for _, kv := range c.Env {
			key, value, _ := strings.Cut(kv, "=")
			env[key] = value
		}
		params.Env = Some(env)
	}
	if c.Dir != "" {
		params.Dir = Some(c.Dir)
	}
	if c.User != "" {
		params.User = Some(c.User)
	}
	if c.TTY {
		params.Tty = Some(true)
	}
	if timeout > 0 {
		params.TimeoutMs = Some(timeout.Milliseconds())
	}

	stream, err := c.exec.run(ctx, c.sprite, params)
	if err != nil {
		return err
	}
	stdout, stderr := orDiscard(c.Stdout), orDiscard(c.Stderr)

	for event, err := range stream.All() {
		if err != nil {
			return err
		}
		switch e := event.(type) {
		case *ExecOutputEvent:
			w := stdout
			if e.Type == ExecOutputEventTypeStderr {
				w = stderr
			}
			data, err := outputBytes(e)
			if err != nil {
				return err
			}
			if _, err := w.Write(data); err != nil {
				return err
			}
		case *ExecResultEvent:
			if e.ExitStatus == nil {
				return errors.New("sprites: exec ended without an exit status")
			}
			if *e.ExitStatus != 0 {
				return &ExitError{Code: int(*e.ExitStatus)}
			}
			return nil
		}
	}
	return errors.New("sprites: exec ended without an exit status")
}

// outputBytes returns the bytes the command wrote. A server that does not know
// OutputEncoding sends text, with no encoding.
func outputBytes(e *ExecOutputEvent) ([]byte, error) {
	if e.Encoding == nil {
		return []byte(e.Data), nil
	}
	if *e.Encoding != string(ExecRequestOutputEncodingBase64) {
		return nil, fmt.Errorf("sprites: unknown exec output encoding %q", *e.Encoding)
	}
	data, err := base64.StdEncoding.DecodeString(e.Data)
	if err != nil {
		return nil, fmt.Errorf("sprites: exec output: %w", err)
	}
	return data, nil
}

// RunStreaming calls Start, then Wait.
func (c *Cmd) RunStreaming(ctx context.Context) error {
	if err := c.Start(ctx); err != nil {
		return err
	}

	return c.Wait()
}

// Output is like Run, but returns stdout. If Stderr is nil, a returned
// *ExitError holds the command's stderr.
func (c *Cmd) Output(ctx context.Context, timeout time.Duration) ([]byte, error) {
	if c.Stdout != nil {
		return nil, errors.New("sprites: Stdout already set")
	}

	var stdout, stderr bytes.Buffer
	c.Stdout = &stdout
	captured := c.Stderr == nil
	if captured {
		c.Stderr = &stderr
	}

	err := c.Run(ctx, timeout)
	var exitErr *ExitError
	if captured && errors.As(err, &exitErr) {
		exitErr.Stderr = stderr.Bytes()
	}

	return stdout.Bytes(), err
}

// CombinedOutput is like Run but returns stdout and stderr combined.
func (c *Cmd) CombinedOutput(ctx context.Context, timeout time.Duration) ([]byte, error) {
	if c.Stdout != nil || c.Stderr != nil {
		return nil, errors.New("sprites: Stdout or Stderr already set")
	}

	var out bytes.Buffer
	c.Stdout, c.Stderr = &out, &out
	err := c.Run(ctx, timeout)

	return out.Bytes(), err
}

// StdinPipe returns a pipe to the command's stdin. Closing it sends EOF.
func (c *Cmd) StdinPipe() (io.WriteCloser, error) {
	if c.Stdin != nil || c.started {
		return nil, errors.New("sprites: StdinPipe after Stdin was set or the command started")
	}

	r, w := io.Pipe()
	c.Stdin, c.stdin = r, r

	return w, nil
}

// StdoutPipe returns a pipe from the command's stdout. It is closed when the
// command exits.
func (c *Cmd) StdoutPipe() (io.ReadCloser, error) {
	if c.Stdout != nil || c.started {
		return nil, errors.New("sprites: StdoutPipe after Stdout was set or the command started")
	}

	r, w := io.Pipe()
	c.Stdout = w
	c.closers = append(c.closers, w)

	return r, nil
}

// StderrPipe returns a pipe from the command's stderr. It is closed when the
// command exits.
func (c *Cmd) StderrPipe() (io.ReadCloser, error) {
	if c.Stderr != nil || c.started {
		return nil, errors.New("sprites: StderrPipe after Stderr was set or the command started")
	}

	r, w := io.Pipe()
	c.Stderr = w
	c.closers = append(c.closers, w)

	return r, nil
}

// Start starts the command and returns once the Sprite accepts it. If ctx is
// done before the command exits, the commaned is Canceled.
func (c *Cmd) Start(ctx context.Context) error {
	if c.started {
		return errors.New("sprites: already started")
	}
	if c.Path == "" && c.sessionID == "" {
		return errors.New("sprites: no command")
	}
	c.started, c.ctx = true, ctx
	if err := c.ctx.Err(); err != nil {
		c.closeStreams()
		return err
	}

	readCtx, stop := context.WithCancel(context.WithoutCancel(c.ctx))
	c.stop = stop
	if err := c.dial(readCtx); err != nil {
		stop()
		c.closeStreams()
		return err
	}

	c.done = make(chan struct{})
	go c.read(readCtx)
	go c.copyStdin(readCtx)
	go c.watch()

	return nil
}

// Wait waits for a started command to exit. A nonzero exit returns an
// *ExitError. A canceled command returns the context's error. A session that
// fails returns an *ExecError.
func (c *Cmd) Wait() error {
	if c.done == nil {
		return errors.New("sprites: Wait needs Start")
	}
	c.mu.Lock()
	if c.finished {
		c.mu.Unlock()
		return errors.New("sprites: Wait was already called")
	}
	c.finished = true
	c.mu.Unlock()

	<-c.done
	c.stop()
	if c.canceled.Load() {
		var exitErr *ExitError
		if c.err == nil || errors.As(c.err, &exitErr) {
			return c.ctx.Err()
		}
	}

	return c.err
}

// Resize resizes the command's terminal.
func (c *Cmd) Resize(rows, cols int) error {
	if !c.TTY {
		return errors.New("sprites: Resize needs a TTY")
	}

	return c.control(map[string]any{"type": "resize", "rows": rows, "cols": cols})
}

// Signal sends signal to a started command.
func (c *Cmd) Signal(signal Signal) error {
	return c.control(map[string]any{"type": "signal", "signal": signal})
}

func (c *Cmd) control(message map[string]any) error {
	data, err := json.Marshal(message)
	if err != nil {
		return err
	}

	return c.write(websocket.MessageText, data)
}

func (c *Cmd) write(typ websocket.MessageType, data []byte) error {
	c.mu.Lock()
	conn := c.conn
	c.mu.Unlock()
	if conn == nil {
		return errors.New("sprites: not started")
	}

	return writeMessage(conn, typ, data)
}

// kill is the default Cancel. It sends KILL over the session. If the session is
// disconnected, it uses the Kill endpoint.
func (c *Cmd) kill() error {
	if err := c.Signal(SignalKILL); err == nil {
		return nil
	}
	ctx, cancel := context.WithTimeout(context.WithoutCancel(c.ctx), execKillWait)
	defer cancel()
	_, err := c.exec.Kill(ctx, c.sprite, c.SessionID(), ExecKillParams{Signal: SignalKILL})
	return err
}

// watch calls Cancel when the context is done. If the command has not exited
// within execKillWait, it stops reading.
func (c *Cmd) watch() {
	select {
	case <-c.done:
	case <-c.ctx.Done():
		select {
		case <-c.done:
			return
		default:
		}
		c.canceled.Store(true)
		if c.Cancel != nil {
			c.Cancel()
		}
		select {
		case <-c.done:
		case <-time.After(execKillWait):
			c.stop()
		}
	}
}

// dial connects to the exec socket and waits for session_info. It starts the
// command or reattaches past the output already received.
func (c *Cmd) dial(ctx context.Context) error {
	query := url.Values{}
	c.mu.Lock()
	sessionID, offset := c.sessionID, c.offset
	c.mu.Unlock()
	if sessionID != "" {
		query.Set("id", sessionID)
		if offset > 0 {
			query.Set("output_offset", strconv.FormatInt(offset, 10))
		}
	} else {
		query["cmd"] = c.Args
		query["env"] = c.Env
		if c.Dir != "" {
			query.Set("dir", c.Dir)
		}
		if c.User != "" {
			query.Set("user", c.User)
		}
		if c.TTY {
			query.Set("tty", "true")
			if c.Rows > 0 && c.Cols > 0 {
				query.Set("rows", strconv.Itoa(c.Rows))
				query.Set("cols", strconv.Itoa(c.Cols))
			}
		}
	}

	dialCtx, cancel := context.WithCancel(c.ctx)
	defer cancel()

	conn, requestID, err := c.exec.client.dialWebSocket(
		dialCtx, "/sprites/"+url.PathEscape(c.sprite)+"/exec", query, nil,
	)
	if err != nil {
		return err
	}
	conn.SetReadLimit(execReadLimit)
	fail := func(err error) error {
		return &ExecError{Err: err, RequestID: requestID, SessionID: sessionID}
	}

	timer := time.AfterFunc(wsDialTimeout, func() { conn.CloseNow() })
	typ, data, err := conn.Read(ctx)
	if !timer.Stop() {
		return fail(errors.New("sprites: timed out waiting for session_info"))
	}
	if err != nil {
		conn.CloseNow()
		return fail(closeError(err))
	}
	var info struct {
		Type      string `json:"type"`
		SessionID string `json:"session_id"`
		TTY       bool   `json:"tty"`
	}
	if typ != websocket.MessageText ||
		json.Unmarshal(data, &info) != nil ||
		info.Type != "session_info" {
		conn.CloseNow()
		return fail(fmt.Errorf("sprites: expected session_info, got %q", data))
	}

	alive := make(chan struct{})
	c.lost.Store(false)
	go keepAlive(conn, alive, &c.lost, &c.busy)

	c.mu.Lock()
	if c.conn == nil {
		c.TTY = info.TTY
	}
	if c.redialed != nil {
		close(c.redialed)
	}
	c.conn, c.alive, c.redialed, c.sessionID = conn, alive, make(chan struct{}), info.SessionID
	c.requestID = requestID
	c.mu.Unlock()

	return nil
}

// reattach redials with exponential backoff, up to execReattaches times.
func (c *Cmd) reattach(ctx context.Context) error {
	delay := &backoff.ExponentialBackOff{
		InitialInterval: execInitialBackoff,
		Multiplier:      2,
		MaxInterval:     execMaxBackoff,
	}
	_, err := backoff.Retry(ctx, func() (struct{}, error) {
		err := c.dial(ctx)
		if err != nil && !retryableDial(ctx, err) {
			return struct{}{}, backoff.Permanent(err)
		}
		return struct{}{}, err
	}, backoff.WithBackOff(delay), backoff.WithMaxTries(execReattaches), backoff.WithMaxElapsedTime(0))

	return err
}

// read delivers output until the command exits or the session fails. It
// reattaches if the connection drops. On return, it sets c.err and closes
// c.done.
func (c *Cmd) read(ctx context.Context) {
	defer close(c.done)
	defer c.closeStreams()

	stdout, stderr := orDiscard(c.Stdout), orDiscard(c.Stderr)
	var writeErr error
	output := func(w io.Writer, p []byte) {
		c.busy.Store(true)
		_, err := w.Write(p)
		c.busy.Store(false)
		if err != nil && writeErr == nil {
			writeErr = err
		}
		c.mu.Lock()
		c.offset += int64(len(p))
		c.mu.Unlock()
	}

	for {
		c.mu.Lock()
		conn, alive := c.conn, c.alive
		requestID, sessionID := c.requestID, c.sessionID
		c.mu.Unlock()

		typ, data, err := conn.Read(ctx)
		if err != nil {
			close(alive)
			conn.CloseNow()
			lost := c.lost.Load()
			dropErr := closeError(err)
			if lost {
				dropErr = errors.New("sprites: exec connection lost")
			}
			dropErr = &ExecError{Err: dropErr, RequestID: requestID, SessionID: sessionID}
			if ctx.Err() == nil && retryableDial(ctx, err) {
				reattachErr := c.reattach(ctx)
				if reattachErr == nil {
					continue
				}
				dropErr = fmt.Errorf("%w; reattach failed: %w", dropErr, reattachErr)
			}
			c.err = dropErr
			return
		}

		code, exited, err := c.frame(typ, data, stdout, stderr, output)
		if err != nil {
			close(alive)
			conn.CloseNow()
			c.err = &ExecError{Err: err, RequestID: requestID, SessionID: sessionID}
			return
		}
		if exited {
			close(alive)
			conn.Close(websocket.StatusNormalClosure, "")
			switch {
			case writeErr != nil:
				c.err = writeErr
			case code != 0:
				c.err = &ExitError{Code: code}
			}
			return
		}
	}
}

// frame handles one message. If the command exited, it returns the exit code
// and true.
func (c *Cmd) frame(
	typ websocket.MessageType,
	data []byte,
	stdout, stderr io.Writer,
	output func(io.Writer, []byte),
) (int, bool, error) {
	if typ == websocket.MessageText {
		var message struct {
			Type     string `json:"type"`
			ExitCode int    `json:"exit_code"`
			Error    string `json:"error"`
		}
		if json.Unmarshal(data, &message) != nil {
			return 0, false, nil
		}
		switch message.Type {
		case "exit":
			return message.ExitCode, true, nil
		case "error":
			return 0, false, sessionError(message.Error)
		}
		return 0, false, nil
	}
	if c.TTY {
		output(stdout, data)
		return 0, false, nil
	}
	if len(data) == 0 {
		return 0, false, errors.New("sprites: empty exec frame")
	}
	switch data[0] {
	case frameStdout:
		output(stdout, data[1:])
	case frameStderr:
		output(stderr, data[1:])
	case frameExit:
		if len(data) != 2 {
			return 0, false, fmt.Errorf("sprites: malformed exit frame %v", data)
		}
		return int(data[1]), true, nil
	}
	return 0, false, nil
}

// copyStdin sends Stdin to the session, followed by EOF.
func (c *Cmd) copyStdin(ctx context.Context) {
	if c.Stdin == nil {
		if !c.TTY && c.Path != "" {
			c.send(ctx, []byte{frameStdinEOF})
		}
		return
	}
	buf := make([]byte, 32<<10)
	for ctx.Err() == nil {
		n, err := c.Stdin.Read(buf[1:])
		if n > 0 {
			frame := buf[1 : 1+n]
			if !c.TTY {
				buf[0] = frameStdin
				frame = buf[:1+n]
			}
			if c.send(ctx, frame) != nil {
				return
			}
		}
		if err != nil {
			if !c.TTY {
				c.send(ctx, []byte{frameStdinEOF})
			}
			return
		}
	}
}

func (c *Cmd) send(ctx context.Context, data []byte) error {
	for {
		c.mu.Lock()
		conn, redialed := c.conn, c.redialed
		c.mu.Unlock()
		err := writeMessage(conn, websocket.MessageBinary, data)
		if err == nil {
			return nil
		}
		select {
		case <-redialed:
		case <-c.done:
			return err
		case <-ctx.Done():
			return err
		}
	}
}

func (c *Cmd) closeStreams() {
	for _, closer := range c.closers {
		closer.Close()
	}
	if c.stdin != nil {
		c.stdin.CloseWithError(io.ErrClosedPipe)
	}
}

func sessionError(message string) error {
	if message == "" {
		message = "exec failed"
	}
	return errors.New("sprites: " + message)
}

// closeError describes a session that closed before the command exited.
func closeError(err error) error {
	if closeErr, ok := errors.AsType[websocket.CloseError](err); ok {
		return sessionClosed{closeErr}
	}
	return err
}

type sessionClosed struct{ websocket.CloseError }

func (e sessionClosed) Error() string {
	if e.Code == websocket.StatusNormalClosure {
		return "sprites: exec session closed without an exit status"
	}
	return fmt.Sprintf("sprites: exec session closed: %s (%d)", e.Reason, e.Code)
}

func (e sessionClosed) Unwrap() error { return e.CloseError }

func orDiscard(w io.Writer) io.Writer {
	if w == nil {
		return io.Discard
	}
	return w
}
