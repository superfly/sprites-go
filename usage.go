package sprites

import (
	"context"
	"net/url"
)

type UsageAPI interface {
	Get(ctx context.Context, params UsageGetParams, opts ...Option) (*UsageResponse, error)
	Sprites(ctx context.Context, params UsageSpritesParams, opts ...Option) (*UsageSpritesResponse, error)
	Sprite(ctx context.Context, sprite string, params UsageSpriteParams, opts ...Option) (*UsageResponse, error)
}

var _ UsageAPI = (*UsageService)(nil)

type UsageService struct {
	client *Client
}

// Read organization usage
//
// CPU and reserved-memory usage for your organization. Use group_by=sprite for a per-sprite breakdown.
func (s *UsageService) Get(ctx context.Context, params UsageGetParams, opts ...Option) (*UsageResponse, error) {
	resp, err := s.client.send(ctx, request{
		method:   "GET",
		path:     "/usage",
		query:    params.query(),
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[UsageResponse](resp)
}

// List sprites with recorded usage
//
// List sprites with recorded usage in the requested period, including deleted sprites.
func (s *UsageService) Sprites(ctx context.Context, params UsageSpritesParams, opts ...Option) (*UsageSpritesResponse, error) {
	resp, err := s.client.send(ctx, request{
		method:   "GET",
		path:     "/usage/filters/sprites",
		query:    params.query(),
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[UsageSpritesResponse](resp)
}

// Read sprite usage
//
// CPU and reserved-memory usage for a sprite. Includes deleted sprites with retained usage.
func (s *UsageService) Sprite(ctx context.Context, sprite string, params UsageSpriteParams, opts ...Option) (*UsageResponse, error) {
	resp, err := s.client.send(ctx, request{
		method:   "GET",
		path:     "/usage/" + url.PathEscape(sprite),
		query:    params.query(),
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[UsageResponse](resp)
}
