package sprites

import (
	"context"
	"crypto/tls"
	"encoding/json"
	"fmt"
	"net/http"
	"net/url"
	"sort"
	"sync"
	"time"

	"github.com/gorilla/websocket"
)

const (
	// maxPoolSize is a sanity cap; checkout fails if pool is full
	maxPoolSize = 100
	// poolDrainThreshold: when checkin and size > this, drain idle conns
	poolDrainThreshold = 20
	// poolDrainTarget: drain down to this many conns when draining
	poolDrainTarget = 10

	dialTimeout     = 30 * time.Second
	keepAliveWindow = 30 * time.Second
)

// controlPool manages a pool of control WebSocket connections for a sprite
type controlPool struct {
	client       *Client
	spriteName   string
	mu           sync.Mutex
	conns        []*controlConn
	pendingDials int // number of dials in progress (outside lock)
	closed       bool
}

// controlConn represents a control WebSocket connection
type controlConn struct {
	ws        *websocket.Conn
	mu        sync.Mutex
	busy      bool
	lastUsed  time.Time
	ctx       context.Context
	cancel    context.CancelFunc
	readCh    chan controlMessage
	closedCh  chan struct{}
	closeOnce sync.Once
}

// controlMessage represents a message on the control connection
type controlMessage struct {
	MessageType int    // WebSocket message type (binary or text)
	Data        []byte // Raw message data
}

// newControlPool creates a new control connection pool for a sprite
func newControlPool(client *Client, spriteName string) *controlPool {
	return &controlPool{
		client:     client,
		spriteName: spriteName,
		conns:      make([]*controlConn, 0, 32),
	}
}

// checkout gets an idle connection from the pool, or creates a new one if needed.
// Dials happen outside the pool lock to avoid blocking all other checkout/checkin
// operations during network I/O (up to 5s).
func (p *controlPool) checkout(ctx context.Context) (*controlConn, error) {
	p.mu.Lock()

	if p.closed {
		p.mu.Unlock()
		return nil, fmt.Errorf("pool is closed")
	}

	// Try to find an idle connection
	for i := 0; i < len(p.conns); i++ {
		conn := p.conns[i]
		conn.mu.Lock()
		if !conn.busy {
			// Check if connection is still alive
			select {
			case <-conn.closedCh:
				// Connection is closed, remove it
				conn.mu.Unlock()
				p.conns = append(p.conns[:i], p.conns[i+1:]...)
				dbg("sprites: removed closed control conn", "sprite", p.spriteName, "pool", len(p.conns))
				i--

				continue
			default:
			}

			conn.busy = true
			conn.mu.Unlock()
			dbg("sprites: checkout control conn", "sprite", p.spriteName, "pool", len(p.conns))
			p.mu.Unlock()

			return conn, nil
		}
		conn.mu.Unlock()
	}

	// No idle connections — dial a new one
	return p.dialLocked(ctx, true)
}

// probe dials a connection to learn whether the sprite accepts control
// connections, and keeps it in the pool for the next checkout.
func (p *controlPool) probe(ctx context.Context) error {
	p.mu.Lock()

	if p.closed {
		p.mu.Unlock()
		return fmt.Errorf("pool is closed")
	}

	_, err := p.dialLocked(ctx, false)

	return err
}

// dialLocked dials a new connection into the pool within maxPoolSize, checked
// out to the caller if busy is set. The caller holds p.mu, which dialLocked
// releases before dialing and does not hold on return.
func (p *controlPool) dialLocked(ctx context.Context, busy bool) (*controlConn, error) {
	if len(p.conns)+p.pendingDials >= maxPoolSize {
		p.mu.Unlock()
		return nil, fmt.Errorf("no available connections in pool (at cap %d)", maxPoolSize)
	}

	// Reserve a slot and release the lock before dialing
	p.pendingDials++
	p.mu.Unlock()

	conn, err := p.dial(ctx)

	// Re-acquire lock to update pool state
	p.mu.Lock()
	defer p.mu.Unlock()
	p.pendingDials--

	if err != nil {
		return nil, err
	}

	// Check if pool was closed while we were dialing
	if p.closed {
		conn.close()
		return nil, fmt.Errorf("pool closed during dial")
	}

	conn.mu.Lock()
	conn.busy = busy
	conn.mu.Unlock()
	p.conns = append(p.conns, conn)
	dbg("sprites: dialed new control conn", "sprite", p.spriteName, "pool", len(p.conns))

	return conn, nil
}

// checkin returns a connection to the pool and may drain idle conns if pool is large
func (p *controlPool) checkin(conn *controlConn) {
	if conn == nil {
		return
	}

	conn.mu.Lock()
	conn.busy = false
	conn.lastUsed = time.Now()
	conn.mu.Unlock()

	dbg("sprites: checkin control conn", "sprite", p.spriteName, "idle_at", conn.lastUsed.Unix())

	p.mu.Lock()
	p.tryDrainLocked()
	p.mu.Unlock()
}

// tryDrainLocked removes idle connections when the pool is large and idle.
// Caller must hold p.mu.
func (p *controlPool) tryDrainLocked() {
	if p.closed || len(p.conns) <= poolDrainThreshold {
		return
	}
	type idleConn struct {
		conn     *controlConn
		lastUsed time.Time
	}
	var idles []idleConn
	for _, c := range p.conns {
		c.mu.Lock()
		if !c.busy {
			select {
			case <-c.closedCh:
				c.mu.Unlock()
				continue
			default:
			}
			idles = append(idles, idleConn{conn: c, lastUsed: c.lastUsed})
		}
		c.mu.Unlock()
	}
	toClose := len(p.conns) - poolDrainTarget
	if toClose <= 0 || len(idles) == 0 {
		return
	}
	if toClose > len(idles) {
		toClose = len(idles)
	}
	sort.Slice(idles, func(i, j int) bool { return idles[i].lastUsed.Before(idles[j].lastUsed) })
	closeSet := make(map[*controlConn]bool, toClose)
	for i := 0; i < toClose; i++ {
		closeSet[idles[i].conn] = true
	}
	for _, c := range p.conns {
		if closeSet[c] {
			c.close()
		}
	}
	newConns := make([]*controlConn, 0, len(p.conns)-toClose)
	for _, c := range p.conns {
		if !closeSet[c] {
			newConns = append(newConns, c)
		}
	}
	p.conns = newConns
	dbg("sprites: drained control pool", "sprite", p.spriteName, "pool_size", len(p.conns))
}

// dial creates a new control WebSocket connection
func (p *controlPool) dial(ctx context.Context) (*controlConn, error) {
	wsURL, err := p.buildControlURL()
	if err != nil {
		return nil, err
	}

	// Set up WebSocket dialer
	dialer := &websocket.Dialer{
		ReadBufferSize:   1024 * 1024, // 1MB
		WriteBufferSize:  1024 * 1024, // 1MB
		HandshakeTimeout: dialTimeout,
	}
	if p.client.netDialContext != nil {
		dialer.NetDialContext = p.client.netDialContext
	}

	// Add TLS config if needed
	if wsURL.Scheme == "wss" {
		dialer.TLSClientConfig = &tls.Config{
			InsecureSkipVerify: false,
		}
	}

	// Set headers including auth and feature flag
	header := http.Header{}
	header.Set("Authorization", fmt.Sprintf("Bearer %s", p.client.token))
	header.Set("User-Agent", p.client.userAgent)
	applyClientSignalHeaders(header, p.client.clientSignals)

	// Connect to WebSocket
	ws, resp, err := dialer.DialContext(ctx, wsURL.String(), header)
	if err != nil {
		return nil, commandConnectionError("failed to dial control connection", err, resp, header)
	}

	connCtx, cancel := context.WithCancel(context.Background())

	conn := &controlConn{
		ws:       ws,
		lastUsed: time.Now(),
		ctx:      connCtx,
		cancel:   cancel,
		readCh:   make(chan controlMessage, 1000), // Large buffer to prevent blocking
		closedCh: make(chan struct{}),
	}

	// Start read loop
	go conn.readLoop()

	p.mu.Lock()
	poolSize := len(p.conns) + 1
	p.mu.Unlock()
	dbg("sprites: created control conn", "sprite", p.spriteName, "pool_size", poolSize)

	return conn, nil
}

// buildControlURL builds the WebSocket URL for the control endpoint
func (p *controlPool) buildControlURL() (*url.URL, error) {
	baseURL := p.client.baseURL

	// Convert HTTP(S) to WS(S)
	if len(baseURL) >= 4 && baseURL[:4] == "http" {
		baseURL = "ws" + baseURL[4:]
	}

	// Parse base URL
	u, err := url.Parse(baseURL)
	if err != nil {
		return nil, fmt.Errorf("invalid base URL: %w", err)
	}

	// Build path (no keep_alive in URL - that's in operation params)
	u.Path = fmt.Sprintf("/v1/sprites/%s/control", p.spriteName)

	return u, nil
}

// close closes all connections in the pool
func (p *controlPool) close() {
	p.mu.Lock()
	defer p.mu.Unlock()

	p.closed = true
	for _, conn := range p.conns {
		conn.close()
	}
	p.conns = nil
}

// readLoop continuously reads messages from the control connection
func (c *controlConn) readLoop() {
	defer func() {
		c.closeOnce.Do(func() {
			close(c.closedCh)
		})
	}()

	for {
		select {
		case <-c.ctx.Done():
			return
		default:
		}

		// Read next message (could be JSON or binary)
		messageType, data, err := c.ws.ReadMessage()
		if err != nil {
			// Connection closed or error
			return
		}

		// Create message wrapper
		msg := controlMessage{
			MessageType: messageType,
			Data:        data,
		}

		// Check if connection is busy (in use by an operation)
		c.mu.Lock()
		busy := c.busy
		c.mu.Unlock()

		if busy {
			// Connection is busy - forward message to operation
			select {
			case c.readCh <- msg:
			case <-c.ctx.Done():
				return
			}
		} else {
			// Connection is idle - handle control messages
			if messageType == websocket.TextMessage {
				// Try to parse as control message
				var ctrlMsg struct {
					Type string `json:"type"`
				}
				if json.Unmarshal(data, &ctrlMsg) == nil {
					switch ctrlMsg.Type {
					case "dial":
						// Server is requesting a new connection - ignore in SDK
					case "keepalive":
						// Keepalive message - stay alive
					default:
						// Unknown message type
					}
				}
			}
			// Binary messages while idle are unexpected, ignore
		}
	}
}

// close closes the control connection
func (c *controlConn) close() {
	c.closeOnce.Do(func() {
		c.cancel()
		if c.ws != nil {
			c.ws.Close()
		}
		close(c.closedCh)
	})
}

// sendRelease sends a release message to return the connection to the pool
func (c *controlConn) sendRelease() error {
	c.mu.Lock()
	defer c.mu.Unlock()

	msg := map[string]interface{}{
		"type": "release",
	}

	return c.ws.WriteJSON(msg)
}
