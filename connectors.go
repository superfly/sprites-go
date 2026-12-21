package sprites

import (
	"context"
	"net/url"
)

type ConnectorsAPI interface {
	List(ctx context.Context, params ConnectorListParams, opts ...Option) (*ConnectionListResponse, error)
	Get(ctx context.Context, id string, opts ...Option) (*ConnectionResponse, error)
	Update(ctx context.Context, id string, params ConnectorUpdateParams, opts ...Option) (*ConnectionResponse, error)
	Delete(ctx context.Context, id string, opts ...Option) error
	Provision(ctx context.Context, params ConnectorProvisionParams, opts ...Option) (*ConnectionResponse, error)
	CreateAPIKey(ctx context.Context, params ConnectorCreateAPIKeyParams, opts ...Option) (*ConnectionResponse, error)
	CreateCustomAPI(ctx context.Context, params ConnectorCreateCustomAPIParams, opts ...Option) (*ConnectionResponse, error)
	TestCustomAPI(ctx context.Context, params ConnectorTestCustomAPIParams, opts ...Option) (*CustomAPITestResponse, error)
	UpdateCustomAPI(ctx context.Context, id string, params ConnectorUpdateCustomAPIParams, opts ...Option) (*ConnectionResponse, error)
	Balance(ctx context.Context, id string, opts ...Option) (*ConnectionBalanceResponse, error)
	Usage(ctx context.Context, id string, opts ...Option) (*ConnectionUsageResponse, error)
	AuthorizeOAuth(ctx context.Context, provider string, params ConnectorAuthorizeOAuthParams, opts ...Option) (*OAuthAuthorizeResponse, error)
	AuthorizeCustomMCP(ctx context.Context, params ConnectorAuthorizeCustomMCPParams, opts ...Option) (*OAuthAuthorizeResponse, error)
	Reauthorize(ctx context.Context, id string, opts ...Option) (*OAuthAuthorizeResponse, error)
	CompleteOAuth(ctx context.Context, provider string, params ConnectorCompleteOAuthParams, opts ...Option) (*ConnectionResponse, error)
}

var _ ConnectorsAPI = (*ConnectorsService)(nil)

type ConnectorsService struct {
	client *Client
}

// List connectors
//
// List connectors configured for the authenticated organization.
func (s *ConnectorsService) List(ctx context.Context, params ConnectorListParams, opts ...Option) (*ConnectionListResponse, error) {
	resp, err := s.client.send(ctx, request{
		method:   "GET",
		path:     "/oauth/connections",
		query:    params.query(),
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[ConnectionListResponse](resp)
}

// Get a connector
//
// Get a single connector by ID.
func (s *ConnectorsService) Get(ctx context.Context, id string, opts ...Option) (*ConnectionResponse, error) {
	resp, err := s.client.send(ctx, request{
		method:   "GET",
		path:     "/oauth/connections/" + url.PathEscape(id),
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[ConnectionResponse](resp)
}

// Update a connector
//
// Update a connector access policy.
func (s *ConnectorsService) Update(ctx context.Context, id string, params ConnectorUpdateParams, opts ...Option) (*ConnectionResponse, error) {
	resp, err := s.client.send(ctx, request{
		method:   "PATCH",
		path:     "/oauth/connections/" + url.PathEscape(id),
		body:     params,
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[ConnectionResponse](resp)
}

// Delete a connector
//
// Delete a connector and its encrypted credentials. A managed OpenRouter connector that still holds prepaid credit is kept and answers 409.
func (s *ConnectorsService) Delete(ctx context.Context, id string, opts ...Option) error {
	resp, err := s.client.send(ctx, request{
		method:   "DELETE",
		path:     "/oauth/connections/" + url.PathEscape(id),
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return err
	}
	return discard(resp)
}

// Provision a connector
//
// Provision a system-managed connector for providers that support platform-managed keys.
func (s *ConnectorsService) Provision(ctx context.Context, params ConnectorProvisionParams, opts ...Option) (*ConnectionResponse, error) {
	resp, err := s.client.send(ctx, request{
		method:   "POST",
		path:     "/oauth/connections/provision",
		body:     params,
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[ConnectionResponse](resp)
}

// Create an API-key connector
//
// Create a connector from a user-provided API key for providers that support key validation.
func (s *ConnectorsService) CreateAPIKey(ctx context.Context, params ConnectorCreateAPIKeyParams, opts ...Option) (*ConnectionResponse, error) {
	resp, err := s.client.send(ctx, request{
		method:   "POST",
		path:     "/oauth/connections/api_key",
		body:     params,
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[ConnectionResponse](resp)
}

// Create a custom API connector
//
// Create a connector for any token-authenticated HTTP API. The connector's `name` is its identity within the organization: creating another custom API connector with the same name updates that connector in place instead of adding a second one. Creating does not test the credential; use the test endpoint for that. Requires full access.
func (s *ConnectorsService) CreateCustomAPI(ctx context.Context, params ConnectorCreateCustomAPIParams, opts ...Option) (*ConnectionResponse, error) {
	resp, err := s.client.send(ctx, request{
		method:   "POST",
		path:     "/oauth/connections/custom_api",
		body:     params,
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[ConnectionResponse](resp)
}

// Test a custom API connector
//
// Send one request to a custom API's test URL with the credential attached, without storing anything. Pass `connection_id` to test a stored connector, filling in only the fields you want to override. The stored credential is only sent to the connector's stored `base_api_url` or `test_url` origin (scheme, host and port); to test against any other origin, send the `access_token` again. The outcome is in the 200 body: credential failures are `status: error`, not an HTTP error. Requires full access.
func (s *ConnectorsService) TestCustomAPI(ctx context.Context, params ConnectorTestCustomAPIParams, opts ...Option) (*CustomAPITestResponse, error) {
	resp, err := s.client.send(ctx, request{
		method:   "POST",
		path:     "/oauth/connections/custom_api/test",
		body:     params,
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[CustomAPITestResponse](resp)
}

// Update a custom API connector
//
// Update a custom API connector. Every field is optional; omitted fields keep their stored value, and a blank `access_token` keeps the stored credential. Moving `base_api_url` or `test_url` to a new origin (scheme, host or port) requires a new `access_token` in the same request and replaces the stored refresh token with the request's `refresh_token`, if any. Only custom API connectors can be updated here; other providers answer 404. Requires full access.
func (s *ConnectorsService) UpdateCustomAPI(ctx context.Context, id string, params ConnectorUpdateCustomAPIParams, opts ...Option) (*ConnectionResponse, error) {
	resp, err := s.client.send(ctx, request{
		method:   "PUT",
		path:     "/oauth/connections/custom_api/" + url.PathEscape(id),
		body:     params,
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[ConnectionResponse](resp)
}

// Get a managed connector's balance
//
// Read the provider's authoritative balance for a managed OpenRouter connector. Only connectors created with the provision endpoint have a balance; bring-your-own-key and OAuth connectors answer 404. Requires an unrestricted token, because the balance is organization-wide financial state.
func (s *ConnectorsService) Balance(ctx context.Context, id string, opts ...Option) (*ConnectionBalanceResponse, error) {
	resp, err := s.client.send(ctx, request{
		method:   "GET",
		path:     "/oauth/connections/" + url.PathEscape(id) + "/balance",
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[ConnectionBalanceResponse](resp)
}

// Get a connector's usage
//
// Read gateway spend telemetry for a connector for the current day, week and month to date, with per-model attribution for the month. Windows are calendar periods in UTC: since midnight today, since Monday 00:00 of this week and since the first of the month, not rolling 24-hour, 7-day or 30-day windows. Only provisioned and platform connectors emit gateway metrics; other connectors answer 404. Results are cached for 60 seconds and lag ingestion, so they may differ from the provider's balance. Requires an unrestricted token.
func (s *ConnectorsService) Usage(ctx context.Context, id string, opts ...Option) (*ConnectionUsageResponse, error) {
	resp, err := s.client.send(ctx, request{
		method:   "GET",
		path:     "/oauth/connections/" + url.PathEscape(id) + "/usage",
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[ConnectionUsageResponse](resp)
}

// Authorize an OAuth connector
//
// Create an OAuth authorization URL for a provider. Use this to start a browser-based consent flow.
func (s *ConnectorsService) AuthorizeOAuth(ctx context.Context, provider string, params ConnectorAuthorizeOAuthParams, opts ...Option) (*OAuthAuthorizeResponse, error) {
	resp, err := s.client.send(ctx, request{
		method:   "GET",
		path:     "/oauth/" + url.PathEscape(provider) + "/authorize",
		query:    params.query(),
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[OAuthAuthorizeResponse](resp)
}

// Authorize a new Custom MCP connection
//
// Discover a remote MCP server and start browser authorization. Open the returned authorization URL in a browser to complete setup.
func (s *ConnectorsService) AuthorizeCustomMCP(ctx context.Context, params ConnectorAuthorizeCustomMCPParams, opts ...Option) (*OAuthAuthorizeResponse, error) {
	resp, err := s.client.send(ctx, request{
		method:   "POST",
		path:     "/oauth/custom_mcp/authorize",
		body:     params,
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[OAuthAuthorizeResponse](resp)
}

// Reauthorize a connector
//
// Start browser authorization for an existing Custom MCP connection using its saved endpoint and scopes. Completing consent renews its grant in place and keeps its gateway URL and access policy.
func (s *ConnectorsService) Reauthorize(ctx context.Context, id string, opts ...Option) (*OAuthAuthorizeResponse, error) {
	resp, err := s.client.send(ctx, request{
		method:   "POST",
		path:     "/oauth/connections/" + url.PathEscape(id) + "/reauthorize",
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[OAuthAuthorizeResponse](resp)
}

// Complete OAuth authorization
//
// Exchange an OAuth authorization code for an encrypted connector.
func (s *ConnectorsService) CompleteOAuth(ctx context.Context, provider string, params ConnectorCompleteOAuthParams, opts ...Option) (*ConnectionResponse, error) {
	resp, err := s.client.send(ctx, request{
		method:   "POST",
		path:     "/oauth/" + url.PathEscape(provider) + "/callback",
		body:     params,
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[ConnectionResponse](resp)
}
