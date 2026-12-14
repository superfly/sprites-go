package sprites

import (
	"context"
)

type ChangefeedAPI interface {
	Follow(ctx context.Context, params ChangefeedFollowParams, opts ...Option) (*Stream[SpriteChangefeedEvent], error)
}

var _ ChangefeedAPI = (*ChangefeedService)(nil)

type ChangefeedService struct {
	client *Client
}

// Follow changes to every Sprite
//
// A live NDJSON feed. Open it, then list Sprites so no change falls between the two; list again after reconnecting. Each change sends the whole record with the fields that `changed`. Keep records by `ref` and keep the newer `updated_at_ms`. Lasts at most an hour. Needs a full-access token.
func (s *ChangefeedService) Follow(ctx context.Context, params ChangefeedFollowParams, opts ...Option) (*Stream[SpriteChangefeedEvent], error) {
	resp, err := s.client.send(ctx, request{
		method:   "GET",
		path:     "/changefeed",
		query:    params.query(),
		accept:   "application/x-ndjson",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return newStream(resp, decodeSpriteChangefeedEvent), nil
}
