package sprites

import (
	"context"
	"errors"
	"net/http"
	"sync"
	"time"

	"github.com/gorilla/websocket"
)

// OrganizationInfo represents organization information attached to a sprite
type OrganizationInfo struct {
	Name string
	URL  string
}

// Sprite represents a sprite instance.
type Sprite struct {
	name   string
	client *Client
	org    *OrganizationInfo

	// Additional fields from API responses
	ID               string
	OrganizationName string
	Status           string
	Config           *SpriteConfig
	Environment      map[string]string
	CreatedAt        time.Time
	UpdatedAt        time.Time
	BucketName       string
	PrimaryRegion    string
	URL              string
	URLSettings      *URLSettings
	Labels           []string
	LastRunningAt    *time.Time
	LastWarmingAt    *time.Time
	StopReason       *StopReason

	// useLegacyExecEndpoint is set to true if /exec/:id returned 404,
	// indicating this sprite requires the legacy /exec?id= format.
	useLegacyExecEndpoint bool

	// Control connection support, guarded by controlMu
	controlMu       sync.Mutex
	supportsControl bool
	controlChecked  bool
	controlProbing  bool
}

// Name returns the sprite's name.
func (s *Sprite) Name() string {
	return s.name
}

// Client returns the client associated with this sprite.
func (s *Sprite) Client() *Client {
	return s.client
}

// Organization returns the organization information associated with this sprite.
func (s *Sprite) Organization() *OrganizationInfo {
	return s.org
}

// Destroy destroys the sprite.
func (s *Sprite) Destroy() error {
	return s.Delete(context.Background())
}

// ensureControlSupport reports whether the sprite supports control
// connections, asking it until it has answered. One still starting is asked
// again next time. Asking waits at most the client's controlInitTimeout, and
// only one caller asks at a time: the others, like a caller that hears no
// answer, use a direct connection instead.
func (s *Sprite) ensureControlSupport(ctx context.Context) bool {
	s.controlMu.Lock()
	if s.controlChecked || s.controlProbing {
		supported := s.supportsControl
		s.controlMu.Unlock()
		return supported
	}

	// If control is disabled at client level, skip the check
	if s.client.disableControl {
		s.controlChecked = true
		s.controlMu.Unlock()
		dbg("sprites: control disabled by client option", "sprite", s.name)

		return false
	}

	s.controlProbing = true
	s.controlMu.Unlock()

	// Try to establish a control connection to test support
	pool := s.client.getOrCreatePool(s.name)
	if url, err := pool.buildControlURL(); err == nil {
		dbg("sprites: attempting control connect", "sprite", s.name, "url", url.String())
	} else {
		dbg("sprites: control url build failed", "sprite", s.name, "err", err)
	}
	ctx, cancel := context.WithTimeout(ctx, s.client.controlInitTimeout)
	defer cancel()
	err := pool.probe(ctx)
	refused := err != nil && controlRefused(err)

	s.controlMu.Lock()
	s.controlProbing = false
	if err == nil || refused {
		s.controlChecked = true
		s.supportsControl = err == nil
	}
	s.controlMu.Unlock()

	if err != nil {
		dbg("sprites: control not available", "sprite", s.name, "final", refused, "err", err)
		return false
	}
	dbg("sprites: control supported", "sprite", s.name)

	return true
}

// controlSupported reports whether the sprite is known to support control
// connections, without asking it.
func (s *Sprite) controlSupported() bool {
	s.controlMu.Lock()
	defer s.controlMu.Unlock()

	return s.supportsControl
}

// controlRefused reports whether a failed control dial means the sprite does
// not accept control connections. It does not when the server gave no answer,
// as while a sprite starts, or answered with an error that may pass.
func controlRefused(err error) bool {
	if !errors.Is(err, websocket.ErrBadHandshake) {
		return false
	}

	var apiErr *APIError
	if errors.As(err, &apiErr) {
		switch {
		case apiErr.StatusCode >= 500,
			apiErr.StatusCode == http.StatusRequestTimeout,
			apiErr.StatusCode == http.StatusTooManyRequests:
			return false
		}
	}

	return true
}
