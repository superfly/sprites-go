package sprites

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"io"
	"net"
	"strings"
	"sync"
	"time"
)

// relayScript connects to host $1, port $2 and relays the connection over the
// command's stdin, stdout, and stderr. It writes one "." to stdout once
// connected, then what the connection sends.
//
// Stdin carries frames: a "SEQUENCE LENGTH" line, then LENGTH bytes. Each frame
// written to the connection is acknowledged with a NUL on stderr. A gap or a
// repeat in the sequence ends the script before anything after it is written.
//
// The agent in the Sprite writes stdin with blocking writes, and reads no
// output and delivers no signal meanwhile. The chain of dds holds a full
// relayWindow, so the agent never blocks on a connection that isn't reading.
//
// The script ends when the connection does, or when stdin does. If writing to
// the connection fails, the rest of stdin is discarded, and what the connection
// sent before that is still read. The script exits with relayPeerClosed if the
// connection ended first.
const relayScript = `exec 3<>"/dev/tcp/$1/$2" || exit 1
printf .
exec 4<&0
dd bs=64k status=none <&3 4<&- &
reader=$!
{
  next=0
  code=0
  while read -r sequence length; do
    if [ "$sequence" != "$next" ]; then
      echo "input was lost on its way to the Sprite" >&2
      code=2
      break
    fi
    if ! dd bs="$length" count=1 iflag=fullblock status=none >&3; then
      exec dd of=/dev/null 2>/dev/null
    fi
    printf '\0' >&2
    next=$((next + 1))
  done
  kill "$reader" 2>/dev/null
  exit "$code"
} < <(exec 3>&- 2>/dev/null; dd bs=64k <&4 | dd bs=64k | dd bs=64k) 4<&- &
writer=$!
wait "$reader"
code=$?
if [ "$code" = 143 ]; then
  wait "$writer"
  code=$?
elif [ "$code" = 0 ]; then
  code=3
fi
kill "$writer" 2>/dev/null
exit "$code"`

const (
	// relayWindow is the most input in flight to a relay. The four pipes between
	// the agent and the script's read loop always hold this much. Linux gives
	// each 16 pages of 4 KiB, but writes can leave pages almost half empty.
	relayWindow = 4 * 32 << 10

	// relayPeerClosed is relayScript's exit status when the other side closed
	// the connection.
	relayPeerClosed = 3

	// relayHeader is room for a frame's header.
	relayHeader = 32

	// relayWait bounds each wait for a relay to end.
	relayWait = 5 * time.Second

	relayKillRetry = 500 * time.Millisecond
)

// Dial connects to the TCP address addr from inside sprite. addr is host:port,
// and an empty host means localhost. ctx only bounds connecting: once Dial
// returns a connection, ctx does not affect it. If ctx is done first, Dial
// returns at once and ends what it started in the background.
//
// If the Sprite cannot connect, the error is a *net.OpError with the Sprite's
// own message. If the API refuses the session it is an *Error, and if the
// session fails it is an *ExecError.
//
// Each connection is a command in the Sprite, so it holds one of the Sprite's
// exec sessions until it is closed. By default a Sprite runs 32 at once. The
// Sprite's image needs bash and dd.
//
// A connection does not survive losing its exec session, unlike a Cmd. Reads
// and writes then return an *ExecError. Deadlines work as for any net.Conn.
// There is no half-close: when either side closes, the whole connection does.
//
// Close waits for the command to end, for a few seconds at most before killing
// it. It returns an error if the connection had failed, or if the Sprite did not
// confirm that everything written reached the other side's socket. If the other
// side closed first, Close does not report what it had not received.
func (s *ExecService) Dial(ctx context.Context, sprite, addr string) (net.Conn, error) {
	type result struct {
		conn *relayConn
		err  error
	}
	dialed := make(chan result, 1)
	go func() {
		conn, err := s.dialRelay(ctx, sprite, addr)
		dialed <- result{conn, err}
	}()

	select {
	case r := <-dialed:
		if r.err != nil {
			return nil, r.err
		}
		return r.conn, nil
	case <-ctx.Done():
		go func() {
			if r := <-dialed; r.conn != nil {
				r.conn.Close()
			}
		}()
		return nil, ctx.Err()
	}
}

// Forward accepts connections on l and relays each to addr, as Dial does, until
// ctx is done or l fails. It closes l and every connection before it returns,
// and returns ctx's error or l's.
//
// A connection that fails does not stop the others. It is reset, and onError is
// called with the reason: an error from Dial, or one that ended the connection
// later. onError may be nil, and may be called from several goroutines at once.
func (s *ExecService) Forward(ctx context.Context, sprite string, l net.Listener, addr string, onError func(error)) error {
	connCtx, cancel := context.WithCancel(ctx)
	stop := context.AfterFunc(ctx, func() { l.Close() })
	var conns sync.WaitGroup
	defer func() {
		stop()
		l.Close()
		cancel()
		conns.Wait()
	}()

	for {
		local, err := l.Accept()
		if err != nil {
			if ctx.Err() != nil {
				return ctx.Err()
			}
			return err
		}

		conns.Go(func() {
			err := s.forwardConn(connCtx, sprite, local, addr)
			if err != nil && connCtx.Err() == nil && onError != nil {
				onError(err)
			}
		})
	}
}

// forwardConn relays local to addr until either side closes or ctx is done. It
// closes local, with a reset if the relay failed.
func (s *ExecService) forwardConn(ctx context.Context, sprite string, local net.Conn, addr string) error {
	defer local.Close()

	remote, err := s.dialRelay(ctx, sprite, addr)
	if err != nil {
		reset(local)
		return err
	}

	stop := context.AfterFunc(ctx, func() {
		local.Close()
		remote.Close()
	})
	defer stop()

	sent := make(chan struct{})
	go func() {
		defer close(sent)
		// Each read becomes one frame, which costs the script a dd. Hiding
		// local's WriteTo makes CopyBuffer use the buffer.
		io.CopyBuffer(remote, struct{ io.Reader }{local}, make([]byte, 32<<10-1-relayHeader))
		remote.Close()
	}()
	io.Copy(local, remote)
	err = remote.Close()
	if err != nil {
		reset(local)
	}
	local.Close()
	<-sent

	return err
}

// reset makes closing conn reset it, so its peer does not take what it received
// for all there was.
func reset(conn net.Conn) {
	if tcp, ok := conn.(*net.TCPConn); ok {
		tcp.SetLinger(0)
	}
}

// relayConn is a connection relayed by a command running relayScript. The
// caller reads from one net.Pipe and writes to another, which is where deadlines
// come from. The command has the other ends.
type relayConn struct {
	net.Conn // the caller's end for reading
	output   net.Conn

	writer net.Conn // the caller's end for writing
	input  net.Conn

	addr    relayAddr
	cmd     *Cmd
	cancel  context.CancelFunc
	close   sync.Once
	closing chan struct{}
	done    chan struct{}

	// err is why the connection failed. It is set before output and input are
	// closed.
	err error

	mu       sync.Mutex
	changed  *sync.Cond
	sequence int
	unacked  []int
	inFlight int
	unread   []byte
	discard  bool
	ended    bool
	message  bytes.Buffer
}

// dialRelay starts a relay to addr and waits until it has connected. If it
// returns an error, the command has ended.
func (s *ExecService) dialRelay(ctx context.Context, sprite, addr string) (*relayConn, error) {
	host, port, err := net.SplitHostPort(addr)
	if err != nil {
		return nil, err
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	if host == "" {
		host = "localhost"
	}

	cmdCtx, cancel := context.WithCancel(context.WithoutCancel(ctx))
	c := &relayConn{
		addr:    relayAddr(net.JoinHostPort(host, port)),
		cmd:     s.Command(sprite, "bash", "-c", relayScript, "bash", host, port),
		cancel:  cancel,
		closing: make(chan struct{}),
		done:    make(chan struct{}),
	}
	c.Conn, c.output = net.Pipe()
	c.writer, c.input = net.Pipe()
	c.changed = sync.NewCond(&c.mu)
	c.cmd.Stdin, c.cmd.Stdout, c.cmd.Stderr = relayInput{c}, relayOutput{c}, relayStderr{c}
	c.cmd.Cancel = c.kill
	c.cmd.noReattach = true

	// Start runs to its end even if ctx is done, since giving up on it could
	// leave a command running whose session ID, which kill needs, never arrived.
	if err := c.cmd.Start(cmdCtx); err != nil {
		cancel()
		return nil, err
	}
	go c.wait()
	go c.deliver()
	stop := context.AfterFunc(ctx, cancel)
	defer stop()

	ready := make([]byte, 1)
	_, err = io.ReadFull(c.Conn, ready)
	if err == nil && ready[0] == '.' && stop() {
		return c, nil
	}

	c.Close()
	var sessionErr *ExecError
	switch {
	case ctx.Err() != nil:
		return nil, ctx.Err()
	case errors.As(c.err, &sessionErr):
		return nil, c.err
	case c.err == nil:
		c.err = errors.New("the relay ended before it connected")
	}

	return nil, &net.OpError{Op: "dial", Net: c.addr.Network(), Addr: c.addr, Err: c.err}
}

// wait waits for the command to end, sets err, and ends the caller's reads and
// writes. A command that outlived its session is killed.
func (c *relayConn) wait() {
	err := c.cmd.Wait()

	c.mu.Lock()
	unconfirmed := len(c.unacked) > 0
	message, _, _ := strings.Cut(strings.TrimSpace(c.message.String()), "\n")
	c.mu.Unlock()

	var sessionErr *ExecError
	var exitErr *ExitError
	lost := errors.As(err, &sessionErr)
	switch {
	case lost:
		c.err = err
	case errors.Is(err, context.Canceled):
		c.err = errors.New("sprites: connection killed before it finished closing")
	case errors.As(err, &exitErr) && exitErr.Code == relayPeerClosed && (message == "" || strings.Contains(message, "Broken pipe")):
		// The other side is done reading, so what it had not confirmed is not a
		// failure. Any other message is an error that a write met, after which
		// the read only saw the connection end.
	case errors.As(err, &exitErr) && message != "":
		c.err = errors.New(strings.TrimPrefix(message, "bash: "))
	case errors.As(err, &exitErr):
		c.err = exitErr
	case unconfirmed:
		c.err = errors.New("sprites: connection closed before everything written was delivered")
	}

	c.mu.Lock()
	c.ended = true
	c.mu.Unlock()
	c.changed.Broadcast()
	c.input.Close()
	if lost {
		c.kill()
	}
	c.cancel()
	close(c.done)
}

// deliver passes on what the command sent as the caller reads it, and ends the
// caller's reads once the command has ended.
func (c *relayConn) deliver() {
	defer c.output.Close()
	for {
		c.mu.Lock()
		for len(c.unread) == 0 && !c.ended {
			c.changed.Wait()
		}
		p := c.unread
		c.unread = nil
		c.mu.Unlock()
		c.changed.Broadcast()
		if len(p) == 0 {
			return
		}

		if _, err := c.output.Write(p); err != nil {
			c.mu.Lock()
			c.discard = true
			c.mu.Unlock()
			c.changed.Broadcast()
			return
		}
	}
}

// kill kills the command with the Kill endpoint, since its session may be lost.
// It retries for up to relayWait.
func (c *relayConn) kill() error {
	ctx, cancel := context.WithTimeout(context.Background(), relayWait)
	defer cancel()
	for {
		_, err := c.cmd.exec.Kill(ctx, c.cmd.sprite, c.cmd.SessionID(), ExecKillParams{Signal: SignalKILL})
		if err == nil || !retryableDial(ctx, err) {
			return err
		}
		select {
		case <-ctx.Done():
		case <-time.After(relayKillRetry):
		}
	}
}

// Read reads what the other side sent.
func (c *relayConn) Read(p []byte) (int, error) {
	n, err := c.Conn.Read(p)
	return n, c.pipeError(err)
}

// Write sends p to the other side.
func (c *relayConn) Write(p []byte) (int, error) {
	n, err := c.writer.Write(p)
	return n, c.pipeError(err)
}

// SetDeadline sets the read and write deadlines.
func (c *relayConn) SetDeadline(t time.Time) error {
	return errors.Join(c.SetReadDeadline(t), c.SetWriteDeadline(t))
}

// SetWriteDeadline sets the deadline for Write.
func (c *relayConn) SetWriteDeadline(t time.Time) error { return c.writer.SetWriteDeadline(t) }

// pipeError returns the reason for an error that says the pipe closed.
func (c *relayConn) pipeError(err error) error {
	if err != io.EOF && err != io.ErrClosedPipe {
		return err
	}
	select {
	case <-c.closing:
		return net.ErrClosed
	default:
	}
	if c.err != nil {
		return c.err
	}

	return err
}

// Close ends the command, which closes the connection in the Sprite. What was
// written before is sent first, if that takes no longer than relayWait.
func (c *relayConn) Close() error {
	c.close.Do(func() {
		close(c.closing)
		c.Conn.Close()
		c.writer.Close()

		timer := time.NewTimer(relayWait)
		defer timer.Stop()
		select {
		case <-c.done:
		case <-timer.C:
			c.cancel()
			<-c.done
		}
	})

	return c.err
}

// RemoteAddr returns the address that was dialed.
func (c *relayConn) RemoteAddr() net.Addr { return c.addr }

type relayAddr string

func (relayAddr) Network() string  { return "tcp" }
func (a relayAddr) String() string { return string(a) }

// relayInput is the command's stdin.
type relayInput struct{ conn *relayConn }

// Read returns one whole frame of what the caller wrote, once relayWindow has
// room for it. Cmd sends each read in one message, so a message that is lost
// takes its header with it and the script sees the gap.
func (r relayInput) Read(p []byte) (int, error) {
	c := r.conn
	c.mu.Lock()
	for c.inFlight+len(p) > relayWindow && !c.ended {
		c.changed.Wait()
	}
	c.mu.Unlock()

	n := 0
	for n == 0 {
		var err error
		if n, err = c.input.Read(p[relayHeader:]); err != nil {
			return 0, err
		}
	}

	c.mu.Lock()
	defer c.mu.Unlock()
	header := fmt.Appendf(nil, "%d %d\n", c.sequence, n)
	copy(p[copy(p, header):], p[relayHeader:relayHeader+n])
	n += len(header)
	c.sequence++
	c.unacked = append(c.unacked, n)
	c.inFlight += n

	return n, nil
}

// relayOutput is the command's stdout. It holds a relayWindow that the caller
// has not read, because acknowledgements arrive behind it: a caller may write
// many requests before it reads the first reply.
type relayOutput struct{ conn *relayConn }

func (w relayOutput) Write(p []byte) (int, error) {
	c := w.conn
	c.mu.Lock()
	defer c.mu.Unlock()
	for len(c.unread) >= relayWindow && !c.discard {
		c.changed.Wait()
	}
	if !c.discard {
		c.unread = append(c.unread, p...)
	}
	c.changed.Broadcast()

	return len(p), nil
}

// relayStderr is the command's stderr: a NUL for each frame delivered, and
// messages.
type relayStderr struct{ conn *relayConn }

func (w relayStderr) Write(p []byte) (int, error) {
	c := w.conn
	c.mu.Lock()
	defer c.mu.Unlock()
	for _, b := range p {
		switch {
		case b != 0:
			c.message.WriteByte(b)
		case len(c.unacked) > 0:
			c.inFlight -= c.unacked[0]
			c.unacked = c.unacked[1:]
		}
	}
	c.changed.Broadcast()

	return len(p), nil
}
