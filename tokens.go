package sprites

import (
	"context"
	"net/url"
)

type TokensAPI interface {
	List(ctx context.Context, opts ...Option) (*TokenList, error)
	Create(ctx context.Context, params TokenCreateParams, opts ...Option) (*CreatedToken, error)
	Attenuate(ctx context.Context, params TokenAttenuateParams, opts ...Option) (*AttenuatedToken, error)
	Revoke(ctx context.Context, tokenID string, opts ...Option) error
	RevokeChild(ctx context.Context, params TokenRevokeChildParams, opts ...Option) error
}

var _ TokensAPI = (*TokensService)(nil)

type TokensService struct {
	client *Client
}

// List tokens
//
// Lists the organization's root tokens.
func (s *TokensService) List(ctx context.Context, opts ...Option) (*TokenList, error) {
	resp, err := s.client.send(ctx, request{
		method:   "GET",
		path:     "/tokens",
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[TokenList](resp)
}

// Mint a token
//
// With `ttl`, mints a child of the presenting token, for example one per agent: `{"ttl":3600,"sprites":{"agent-7":["read","exec","fs"]}}`. The child keeps every restriction of its parent; a request for more than the parent allows is refused with 400. A child cannot mint its own children unless `mint_ttl` allows it, and a parent's `mint_ttl` bounds `ttl`; a token eight levels below its root cannot mint. Without `ttl`, creates a new root token restricted only by its `policy`, `privileges` and `sprite`, which `DELETE /v1/tokens/{token_id}` revokes; this needs `org_admin` and a token with no `mint_ttl` or `max_sprites` limit. An opaque token issued before the organization moved to macaroons creates roots only: a request for a child from one is refused with 400. The token is shown once.
func (s *TokensService) Create(ctx context.Context, params TokenCreateParams, opts ...Option) (*CreatedToken, error) {
	resp, err := s.client.send(ctx, request{
		method:   "POST",
		path:     "/tokens",
		body:     params,
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[CreatedToken](resp)
}

// Narrow a token in place
//
// Narrows the presenting token as its holder could offline, for a client without a macaroon library: `{"ttl":3600,"privileges":[]}` returns a read-only copy that lives an hour. Takes the fields of `POST /v1/tokens`, with `ttl` optional. Nothing is stored: the copy dies with the token it narrows and cannot be revoked by itself. Asking for more than the token allows is refused with 400.
func (s *TokensService) Attenuate(ctx context.Context, params TokenAttenuateParams, opts ...Option) (*AttenuatedToken, error) {
	resp, err := s.client.send(ctx, request{
		method:   "POST",
		path:     "/tokens/attenuate",
		body:     params,
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[AttenuatedToken](resp)
}

// Revoke a token
//
// Given a root token's id, revokes the root and every token minted or narrowed from it. Given a minted child's id (returned by `POST /v1/tokens` or `GET /v1/tokens/self`), revokes only that child, copies narrowed from it, and every token minted from it below, without affecting its parent or siblings.
func (s *TokensService) Revoke(ctx context.Context, tokenID string, opts ...Option) error {
	resp, err := s.client.send(ctx, request{
		method:   "DELETE",
		path:     "/tokens/" + url.PathEscape(tokenID),
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return err
	}
	return discard(resp)
}

// Revoke a child token
//
// Revokes one minted token, every copy narrowed from it, and every token minted from it below (a child is made from its parent and carries its `ChildId`), without touching its parent or siblings. Needs `org_admin`, which an unrestricted opaque token also has.
func (s *TokensService) RevokeChild(ctx context.Context, params TokenRevokeChildParams, opts ...Option) error {
	resp, err := s.client.send(ctx, request{
		method:   "POST",
		path:     "/tokens/revoke",
		body:     params,
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return err
	}
	return discard(resp)
}
