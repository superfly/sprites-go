package sprites

import (
	"encoding/json"
	"fmt"
	"net/url"
	"strconv"
	"time"
)

// Connector access policy
type AccessPolicy struct {
	// When true, all sprites in the organization may use this connector.
	AllowAll *bool `json:"allow_all,omitempty"`
	// Labels the calling sprite must have. All listed labels are required.
	SpriteLabels []string `json:"sprite_labels,omitempty"`
	// Sprite name prefix required to use this connector.
	NamePrefix *string `json:"name_prefix,omitempty"`
	// Provider API paths the connector may call. Supports exact paths and trailing `*` prefix wildcards.
	AllowedEndpoints []string `json:"allowed_endpoints,omitempty"`
	// Provider API paths the connector may not call, matched without regard to case. Block rules are checked before allow rules.
	BlockedEndpoints []string `json:"blocked_endpoints,omitempty"`
}

// ToParams converts AccessPolicy to the AccessPolicyParams that sends it back.
func (r AccessPolicy) ToParams() AccessPolicyParams {
	var p AccessPolicyParams
	if r.AllowAll != nil {
		p.AllowAll = Some(*r.AllowAll)
	}
	if !isZero(r.SpriteLabels) {
		p.SpriteLabels = Some(r.SpriteLabels)
	}
	if r.NamePrefix != nil {
		p.NamePrefix = Some(*r.NamePrefix)
	}
	if !isZero(r.AllowedEndpoints) {
		p.AllowedEndpoints = Some(r.AllowedEndpoints)
	}
	if !isZero(r.BlockedEndpoints) {
		p.BlockedEndpoints = Some(r.BlockedEndpoints)
	}
	return p
}

// Connector access policy
type AccessPolicyParams struct {
	// When true, all sprites in the organization may use this connector.
	AllowAll Opt[bool] `json:"allow_all,omitzero"`
	// Labels the calling sprite must have. All listed labels are required.
	SpriteLabels Opt[[]string] `json:"sprite_labels,omitzero"`
	// Sprite name prefix required to use this connector.
	NamePrefix Opt[string] `json:"name_prefix,omitzero"`
	// Provider API paths the connector may call. Supports exact paths and trailing `*` prefix wildcards.
	AllowedEndpoints Opt[[]string] `json:"allowed_endpoints,omitzero"`
	// Provider API paths the connector may not call, matched without regard to case. Block rules are checked before allow rules.
	BlockedEndpoints Opt[[]string] `json:"blocked_endpoints,omitzero"`
}

type AttenuatedToken struct {
	// The narrowed `fm2_...` token.
	Token string `json:"token"`
}

type AutoIdle struct {
	Bool         *bool
	AutoIdleMode *AutoIdleMode
}

func (u AutoIdle) IsZero() bool {
	return u.Bool == nil && u.AutoIdleMode == nil
}

func (u AutoIdle) MarshalJSON() ([]byte, error) {
	switch {
	case u.Bool != nil:
		return json.Marshal(*u.Bool)
	case u.AutoIdleMode != nil:
		return json.Marshal(*u.AutoIdleMode)
	}
	return []byte("null"), nil
}

func (u *AutoIdle) UnmarshalJSON(data []byte) error {
	switch jsonKind(data) {
	case 'n':
		return nil
	case 'b':
		u.Bool = new(bool)
		return json.Unmarshal(data, u.Bool)
	case 's':
		u.AutoIdleMode = new(AutoIdleMode)
		return json.Unmarshal(data, u.AutoIdleMode)
	}
	return fmt.Errorf("sprites: cannot decode %s as AutoIdle", data)
}

type AutoIdleMode string

const (
	AutoIdleModeWarm    AutoIdleMode = "warm"
	AutoIdleModeSuspend AutoIdleMode = "suspend"
)

// A durable sprite automation
type Automation struct {
	Action    AutomationAction `json:"action"`
	CreatedAt time.Time        `json:"created_at"`
	Enabled   bool             `json:"enabled"`
	ID        string           `json:"id"`
	// Exec failure or interrupted execution.
	LastError *string `json:"last_error,omitempty"`
	// Latest exec exit code, or null if unavailable.
	LastExitCode *int64 `json:"last_exit_code,omitempty"`
	// When the latest exec completed.
	LastFinishedAt *time.Time `json:"last_finished_at,omitempty"`
	// Latest occurrence considered by the scheduler.
	LastScheduledAt *time.Time `json:"last_scheduled_at,omitempty"`
	// Overlap when an earlier scheduled batch is still active.
	LastSkipReason *string `json:"last_skip_reason,omitempty"`
	// Latest occurrence skipped, because it was over one hour late or an earlier batch was still active.
	LastSkippedAt *time.Time `json:"last_skipped_at,omitempty"`
	// When the automation was triggered. This does not indicate guest readiness or job completion.
	LastTriggeredAt *time.Time `json:"last_triggered_at,omitempty"`
	Name            string     `json:"name"`
	// Next cron time, or null while paused.
	NextRunAt *time.Time `json:"next_run_at,omitempty"`
	// Next five cron times, or an empty list while paused.
	NextRuns  []string          `json:"next_runs,omitempty"`
	UpdatedAt time.Time         `json:"updated_at"`
	When      AutomationTrigger `json:"when"`
}

// One action per automation
type AutomationAction struct {
	// Exec only. none (default) takes no further lifecycle action; normal auto-idle still applies. sleep_if_woken sleeps after the batch only if it woke the sprite. sleep always sleeps after the batch, even if already awake or the command fails; it overrides simultaneous wake actions and other after policies. Sleeping suspends the sprite. If its config sets auto_idle to warm or false, it warm-stops instead, unless the run found it suspended.
	After AutomationActionAfter `json:"after,omitempty"`
	// Required for exec. Run a script for shell syntax or multiple steps.
	Argv []string `json:"argv,omitempty"`
	// Optional duration in seconds, 1–86400. Exec defaults to 300 seconds (5 minutes), then cancels the command and applies after. Wake holds the sprite awake for this duration after readiness, then puts it to sleep. Wake without timeout uses normal idle policy.
	Timeout *int64 `json:"timeout,omitempty"`
	// Wake ensures the sprite is awake. Exec wakes if necessary and runs argv even if already awake.
	Type AutomationActionType `json:"type"`
}

// ToParams converts AutomationAction to the AutomationActionParams that sends it back.
func (r AutomationAction) ToParams() AutomationActionParams {
	var p AutomationActionParams
	p.After = r.After
	if !isZero(r.Argv) {
		p.Argv = Some(r.Argv)
	}
	if r.Timeout != nil {
		p.Timeout = Some(*r.Timeout)
	}
	p.Type = r.Type
	return p
}

type AutomationActionAfter string

const (
	AutomationActionAfterNone         AutomationActionAfter = "none"
	AutomationActionAfterSleepIfWoken AutomationActionAfter = "sleep_if_woken"
	AutomationActionAfterSleep        AutomationActionAfter = "sleep"
)

// One action per automation
type AutomationActionParams struct {
	// Exec only. none (default) takes no further lifecycle action; normal auto-idle still applies. sleep_if_woken sleeps after the batch only if it woke the sprite. sleep always sleeps after the batch, even if already awake or the command fails; it overrides simultaneous wake actions and other after policies. Sleeping suspends the sprite. If its config sets auto_idle to warm or false, it warm-stops instead, unless the run found it suspended.
	After AutomationActionAfter `json:"after,omitempty"`
	// Required for exec. Run a script for shell syntax or multiple steps.
	Argv Opt[[]string] `json:"argv,omitzero"`
	// Optional duration in seconds, 1–86400. Exec defaults to 300 seconds (5 minutes), then cancels the command and applies after. Wake holds the sprite awake for this duration after readiness, then puts it to sleep. Wake without timeout uses normal idle policy.
	Timeout Opt[int64] `json:"timeout,omitzero"`
	// Wake ensures the sprite is awake. Exec wakes if necessary and runs argv even if already awake.
	Type AutomationActionType `json:"type"`
}

type AutomationActionType string

const (
	AutomationActionTypeWake AutomationActionType = "wake"
	AutomationActionTypeExec AutomationActionType = "exec"
)

// Named automation list
type AutomationListResponse struct {
	Data []Automation `json:"data"`
}

// Create or update a named automation
type AutomationParams struct {
	// Defaults to wake.
	Action AutomationActionParams `json:"action,omitzero"`
	// False pauses automatic occurrences while retaining settings and history. Manual runs remain available. Resuming waits for the next cron occurrence.
	Enabled Opt[bool] `json:"enabled,omitzero"`
	// Required when creating an automation. Omitted fields are retained when updating.
	When AutomationTriggerParams `json:"when,omitzero"`
}

// Named automation response
type AutomationResponse struct {
	Data Automation `json:"data"`
}

// Cron trigger
type AutomationTrigger struct {
	// Required for cron. Exactly five cron fields (minute hour day-of-month month day-of-week), with a maximum scheduled frequency of once per minute per automation. Both day fields must match when restricted.
	Expression *string `json:"expression,omitempty"`
	// Cron only. IANA time zone the expression's wall-clock fields match in; Etc/UTC is returned as UTC. Times in responses stay UTC. A local time skipped by a daylight-saving gap fires once at the first instant after the gap; a repeated local time fires once, at its first occurrence. Omitting timezone on update keeps the current zone; changing the zone of an existing automation is rejected, so delete and recreate it.
	Timezone *string               `json:"timezone,omitempty"`
	Type     AutomationTriggerType `json:"type"`
}

// ToParams converts AutomationTrigger to the AutomationTriggerParams that sends it back.
func (r AutomationTrigger) ToParams() AutomationTriggerParams {
	var p AutomationTriggerParams
	if r.Expression != nil {
		p.Expression = Some(*r.Expression)
	}
	if r.Timezone != nil {
		p.Timezone = Some(*r.Timezone)
	}
	p.Type = r.Type
	return p
}

// Cron trigger
type AutomationTriggerParams struct {
	// Required for cron. Exactly five cron fields (minute hour day-of-month month day-of-week), with a maximum scheduled frequency of once per minute per automation. Both day fields must match when restricted.
	Expression Opt[string] `json:"expression,omitzero"`
	// Cron only. IANA time zone the expression's wall-clock fields match in; Etc/UTC is returned as UTC. Times in responses stay UTC. A local time skipped by a daylight-saving gap fires once at the first instant after the gap; a repeated local time fires once, at its first occurrence. Omitting timezone on update keeps the current zone; changing the zone of an existing automation is rejected, so delete and recreate it.
	Timezone Opt[string]           `json:"timezone,omitzero"`
	Type     AutomationTriggerType `json:"type"`
}

type AutomationTriggerType string

const (
	AutomationTriggerTypeCron AutomationTriggerType = "cron"
)

// An RFC 9457 problem: the organization's plan or billing blocks the request
type BillingProblem struct {
	Type         string `json:"type"`
	Title        string `json:"title"`
	Status       int64  `json:"status"`
	Detail       string `json:"detail"`
	Code         string `json:"code"`
	Retryable    bool   `json:"retryable"`
	ErrorMessage string `json:"error"`
	Message      string `json:"message"`
	// Where to resolve the problem
	ResolveURL *string `json:"resolve_url,omitempty"`
	// Who can resolve the problem
	ResolvedBy *string `json:"resolved_by,omitempty"`
	// Whether the request may succeed once the problem is resolved
	RetryAfterResolution *bool   `json:"retry_after_resolution,omitempty"`
	Instance             *string `json:"instance,omitempty"`
	RequestID            *string `json:"request_id,omitempty"`
	// The organization's sprite limit, for limit problems
	Limit *int64 `json:"limit,omitempty"`
	// The organization's sprite count, for limit problems
	Count *int64 `json:"count,omitempty"`
}

func (e *BillingProblem) Error() string {
	return "sprites: " + e.Message
}

// `changefeed_status` (`following`, then `timeout`), `sprite` (`{sprite, changed}`), `sprite_deleted` (`{ref, name}`), `automations` (`{ref, automations}`), or `heartbeat` (`{at_ms}`) every 15 seconds.
type ChangefeedEvent struct {
	Changed []string            `json:"changed,omitempty"`
	Sprite  *Sprite             `json:"sprite,omitempty"`
	Type    ChangefeedEventType `json:"type"`
}

type ChangefeedEventType string

const (
	ChangefeedEventTypeChangefeedStatus ChangefeedEventType = "changefeed_status"
	ChangefeedEventTypeSprite           ChangefeedEventType = "sprite"
	ChangefeedEventTypeSpriteDeleted    ChangefeedEventType = "sprite_deleted"
	ChangefeedEventTypeAutomations      ChangefeedEventType = "automations"
	ChangefeedEventTypeHeartbeat        ChangefeedEventType = "heartbeat"
)

type ChangefeedFollowParams struct {
	// Only Sprites with this label.
	Label Opt[string] `json:"label,omitzero"`
	// End the feed sooner. At most 3600000.
	TimeoutMs Opt[int64] `json:"timeout_ms,omitzero"`
}

func (p ChangefeedFollowParams) query() url.Values {
	q := url.Values{}
	if v, ok := p.Label.Get(); ok {
		q.Set("label", v)
	}
	if v, ok := p.TimeoutMs.Get(); ok {
		q.Set("timeout_ms", strconv.FormatInt(v, 10))
	}
	return q
}

// A checkpoint of the filesystem and its services (not memory).
type Checkpoint struct {
	Comment    *string    `json:"comment,omitempty"`
	CreateTime *time.Time `json:"create_time,omitempty"`
	// `v1`, `v2`, and so on, unless you chose an id.
	ID string `json:"id"`
	// Always false on S2.
	IsAuto *bool `json:"is_auto,omitempty"`
}

// Both fields are optional.
type CheckpointCreateParams struct {
	// At most 512 bytes.
	Comment Opt[string] `json:"comment,omitzero"`
	// Starts with a letter or digit, then letters, digits, `_`, `.`, `:`, or `-`; at most 128 bytes. Omitted ids become the next `vN`. Reusing one fails with `checkpoint_already_exists`.
	ID Opt[string] `json:"id,omitzero"`
}

type CheckpointList []Checkpoint

// Checkpoint create by `/v1/sprites/{name}` ends with an `info` line, `  ID: vN`; restore by checkpoint ID ends with `complete`.
type CheckpointProgressEvent struct {
	Data *string                     `json:"data,omitempty"`
	Type CheckpointProgressEventType `json:"type"`
}

type CheckpointProgressEventType string

const (
	CheckpointProgressEventTypeInfo     CheckpointProgressEventType = "info"
	CheckpointProgressEventTypeComplete CheckpointProgressEventType = "complete"
)

// The organization runs as many sprites at once as its plan allows
type ConcurrentLimitError struct {
	Message          string `json:"message"`
	Limit            *int64 `json:"limit,omitempty"`
	CurrentCount     *int64 `json:"current_count,omitempty"`
	UpgradeAvailable bool   `json:"upgrade_available"`
	UpgradeMessage   string `json:"upgrade_message"`
	UpgradeURL       string `json:"upgrade_url"`
}

func (e *ConcurrentLimitError) Error() string {
	return "sprites: " + e.Message
}

// Connector
type Connection struct {
	// Connector ID used in gateway URLs.
	ID string `json:"id"`
	// Provider key. See https://fly.io/sprites/ecosystem/ for current connectors.
	Provider string `json:"provider"`
	// Provider account, workspace, or key identifier.
	ProviderAccountID *string `json:"provider_account_id,omitempty"`
	// Human-readable provider account name.
	ProviderAccountName *string `json:"provider_account_name,omitempty"`
	// Comma-separated OAuth scopes granted to the connector.
	Scopes *string `json:"scopes,omitempty"`
	// How the connector was created.
	ConnectionType ConnectionType `json:"connection_type"`
	// Policy controlling which sprites and provider endpoints may use this connector.
	AccessPolicy AccessPolicy `json:"access_policy"`
	// Provider-specific metadata such as workspace URLs, custom API base URLs, or icon references.
	ProviderInfo ProviderInfo `json:"provider_info"`
	// Sprites user ID that created or owns the connector.
	UserID *string `json:"user_id,omitempty"`
	// When the stored token expires, if the provider issues expiring tokens.
	TokenExpiresAt *time.Time `json:"token_expires_at,omitempty"`
	// Whether Sprites has detected that a Custom MCP connection needs reauthorization.
	NeedsReauth *bool `json:"needs_reauth,omitempty"`
	// When the connector was created.
	InsertedAt time.Time `json:"inserted_at"`
	// When the connector was last updated.
	UpdatedAt time.Time `json:"updated_at"`
	// Provider-specific curl snippet showing how to call the connector through the gateway. The host is the deployment's connector gateway origin, which defaults to the API host.
	UsageSnippet *string `json:"usage_snippet,omitempty"`
	// Provider notes about this connection, derived from its saved settings.
	Notes []ProviderNote `json:"notes,omitempty"`
	// Number of the organization's sprites the access policy admits. Present in lists.
	SpriteCount *int64 `json:"sprite_count,omitempty"`
}

// Managed connector balance
type ConnectionBalance struct {
	// Spend limit on the managed key in USD. Null when the key has no limit.
	LimitUsd *float64 `json:"limit_usd,omitempty"`
	// Spend recorded by the provider against the managed key in USD.
	UsageUsd float64 `json:"usage_usd"`
	// Remaining credit in USD. Null when the key has no limit.
	RemainingUsd *float64 `json:"remaining_usd,omitempty"`
	// Whether the provider has disabled the managed key.
	Disabled bool `json:"disabled"`
	// Provider identifier of the managed key.
	KeyHash string `json:"key_hash"`
}

// Managed connector balance response
type ConnectionBalanceResponse struct {
	// Balance as reported by the provider.
	Balance ConnectionBalance `json:"balance"`
}

// Connector list response
type ConnectionListResponse struct {
	// Connectors configured for the organization.
	Connections []Connection `json:"connections"`
}

// Connector response
type ConnectionResponse struct {
	// Sanitized connector. Secrets and encrypted token fields are never returned.
	Connection Connection `json:"connection"`
}

type ConnectionType string

const (
	ConnectionTypeOAuth       ConnectionType = "oauth"
	ConnectionTypeAPIKey      ConnectionType = "api_key"
	ConnectionTypeProvisioned ConnectionType = "provisioned"
	ConnectionTypeInternal    ConnectionType = "internal"
	ConnectionTypeObjectStore ConnectionType = "object_store"
	ConnectionTypePlatform    ConnectionType = "platform"
	ConnectionTypeNetwork     ConnectionType = "network"
)

// Connector usage
type ConnectionUsage struct {
	// Spend since midnight UTC today in USD.
	DailyUsd *float64 `json:"daily_usd,omitempty"`
	// Spend since Monday 00:00 UTC of the current week in USD.
	WeeklyUsd *float64 `json:"weekly_usd,omitempty"`
	// Spend since 00:00 UTC on the first of the month in USD.
	MonthlyUsd *float64 `json:"monthly_usd,omitempty"`
	// Spend per one-hour bucket since midnight UTC today.
	DailySeries []UsagePoint `json:"daily_series"`
	// Spend per six-hour bucket since Monday 00:00 UTC of the current week.
	WeeklySeries []UsagePoint `json:"weekly_series"`
	// Spend per one-day bucket since the first of the month.
	MonthlySeries []UsagePoint `json:"monthly_series"`
	// Spend attributed to each model, month to date.
	ModelBreakdown []UsageModelBreakdown `json:"model_breakdown"`
}

// Connector usage response
type ConnectionUsageResponse struct {
	// Usage from the Sprites gateway's own telemetry. It lags ingestion and may differ from the provider's balance.
	Usage ConnectionUsage `json:"usage"`
}

// Start authorization for a new Custom MCP connection
type ConnectorAuthorizeCustomMCPParams struct {
	// HTTPS Streamable HTTP endpoint for the MCP server.
	ServerURL string `json:"server_url"`
	// Display name for the connection. Defaults to a name derived from the MCP server hostname.
	ConnectionName Opt[string] `json:"connection_name,omitzero"`
	// Comma-separated OAuth scopes to request.
	Scopes Opt[string] `json:"scopes,omitzero"`
}

// OAuth authorize query parameters
type ConnectorAuthorizeOAuthParams struct {
	// Comma-separated scopes to request. Replaces the default scope set for this authorization URL.
	Scopes Opt[string] `json:"scopes,omitzero"`
	// Comma-separated scopes to add to any scopes already granted for this provider.
	AddScopes Opt[string] `json:"add_scopes,omitzero"`
	// OAuth callback URI. Defaults to the Sprites API callback for the provider.
	RedirectURI Opt[string] `json:"redirect_uri,omitzero"`
	// Optional state value. If omitted, Sprites generates one that ties the callback to the organization.
	State Opt[string] `json:"state,omitzero"`
	// Base URL of a self-hosted provider, such as a Discourse forum
	SiteURL Opt[string] `json:"site_url,omitzero"`
	// Application name shown during consent, for providers that ask for one
	ApplicationName Opt[string] `json:"application_name,omitzero"`
	// Where the provider sends the browser after consent, for providers that support it
	AuthRedirect Opt[string] `json:"auth_redirect,omitzero"`
	// User to associate with the connector
	UserID Opt[string] `json:"user_id,omitzero"`
}

func (p ConnectorAuthorizeOAuthParams) query() url.Values {
	q := url.Values{}
	if v, ok := p.Scopes.Get(); ok {
		q.Set("scopes", v)
	}
	if v, ok := p.AddScopes.Get(); ok {
		q.Set("add_scopes", v)
	}
	if v, ok := p.RedirectURI.Get(); ok {
		q.Set("redirect_uri", v)
	}
	if v, ok := p.State.Get(); ok {
		q.Set("state", v)
	}
	if v, ok := p.SiteURL.Get(); ok {
		q.Set("site_url", v)
	}
	if v, ok := p.ApplicationName.Get(); ok {
		q.Set("application_name", v)
	}
	if v, ok := p.AuthRedirect.Get(); ok {
		q.Set("auth_redirect", v)
	}
	if v, ok := p.UserID.Get(); ok {
		q.Set("user_id", v)
	}
	return q
}

// OAuth callback request
type ConnectorCompleteOAuthParams struct {
	// Authorization code returned by the provider.
	Code Opt[string] `json:"code,omitzero"`
	// The credential, for providers whose flow does not hand back a `code`. One of `code`, `credential` or `payload` is required.
	Credential Opt[string] `json:"credential,omitzero"`
	// The provider's payload, for providers that hand back one instead of a `code`
	Payload Opt[string] `json:"payload,omitzero"`
	// Redirect URI used to create the authorization URL.
	RedirectURI Opt[string] `json:"redirect_uri,omitzero"`
	// State value from the authorize response.
	State Opt[string] `json:"state,omitzero"`
	// Initial access policy. Empty or missing policies deny sprite use until updated.
	AccessPolicy AccessPolicyParams `json:"access_policy,omitzero"`
	// User to associate with the connector, when the provider does not name one
	UserID Opt[string] `json:"user_id,omitzero"`
}

// API-key connector request
type ConnectorCreateAPIKeyParams struct {
	// API-key provider.
	Provider string `json:"provider"`
	// Provider API key. For Amazon Bedrock, supply a long-term API key. Stored encrypted and never returned by the API.
	APIKey string `json:"api_key"`
	// Required for Upstash Redis: immutable HTTPS database REST URL. Not used by fixed-host providers.
	BaseAPIURL Opt[string] `json:"base_api_url,omitzero"`
	// AWS region for Amazon Bedrock. Defaults to us-west-2 and stays fixed when the key is replaced.
	Region Opt[string] `json:"region,omitzero"`
	// Initial access policy. Empty or missing policies deny sprite use until updated.
	AccessPolicy AccessPolicyParams `json:"access_policy,omitzero"`
}

// Custom API connector request
type ConnectorCreateCustomAPIParams struct {
	// Connector name. This is the connector's unique identity within the organization: creating a second custom API connector with the same name updates the existing connector in place rather than creating another one.
	Name string `json:"name"`
	// Base URL of the provider API. Gateway paths are appended to it when a sprite calls the connector.
	BaseAPIURL string `json:"base_api_url"`
	// Credential sent to the provider. Stored encrypted and never returned by the API.
	AccessToken string `json:"access_token"`
	// Where the credential is placed on provider requests. `header` sends an `Authorization` header prefixed by `auth_header_prefix`; `url_path` substitutes it into `auth_url_path_template`; `query_param` adds it as the `auth_query_param_name` query parameter; `custom_header` sends it as the `auth_custom_header_name` header. Defaults to `header`.
	AuthMethod CustomAPIAuthMethod `json:"auth_method,omitempty"`
	// Prefix for the `Authorization` header value when `auth_method` is `header`. Defaults to `Bearer`. An empty string sends the bare credential.
	AuthHeaderPrefix Opt[string] `json:"auth_header_prefix,omitzero"`
	// Path segment inserted between `base_api_url` and the requested path when `auth_method` is `url_path`. `{token}` is replaced with the credential.
	AuthURLPathTemplate Opt[string] `json:"auth_url_path_template,omitzero"`
	// Query parameter that carries the credential when `auth_method` is `query_param`. Defaults to `api_key`.
	AuthQueryParamName Opt[string] `json:"auth_query_param_name,omitzero"`
	// Header that carries the credential when `auth_method` is `custom_header`. Defaults to `X-Api-Key`. Reserved hop-by-hop and identity headers are rejected.
	AuthCustomHeaderName Opt[string] `json:"auth_custom_header_name,omitzero"`
	// URL the connector test fetches with the credential attached. For `auth_method` `url_path` give a path relative to `base_api_url` (such as `/me`), because the test joins `base_api_url`, the token path and this value; for every other method give an absolute URL. Stored for later tests; creating a connector does not run the test.
	TestURL Opt[string] `json:"test_url,omitzero"`
	// Free-form description shown in the dashboard.
	Description Opt[string] `json:"description,omitzero"`
	// Optional refresh token stored alongside the credential. Stored encrypted and never returned.
	RefreshToken Opt[string] `json:"refresh_token,omitzero"`
	// Initial access policy. Empty or missing policies deny sprite use until updated.
	AccessPolicy AccessPolicyParams `json:"access_policy,omitzero"`
}

// List connectors query parameters
type ConnectorListParams struct {
	// Optional provider filter.
	Provider Opt[string] `json:"provider,omitzero"`
}

func (p ConnectorListParams) query() url.Values {
	q := url.Values{}
	if v, ok := p.Provider.Get(); ok {
		q.Set("provider", v)
	}
	return q
}

// Provision connector request
type ConnectorProvisionParams struct {
	// Provider to provision.
	Provider string `json:"provider"`
}

// Custom API connector test request
type ConnectorTestCustomAPIParams struct {
	// Existing custom API connector to test. When set, omitted or blank fields fall back to the connector's stored credential and settings, so a stored connector can be re-tested without resending its token. The stored credential is only sent to the connector's stored `base_api_url` or `test_url` origin (scheme, host and port); testing against any other origin needs `access_token`.
	ConnectionID Opt[string] `json:"connection_id,omitzero"`
	// Credential to test. Required unless `connection_id` supplies the stored one, which it does only for a request to the connector's stored origins.
	AccessToken Opt[string] `json:"access_token,omitzero"`
	// URL fetched with the credential attached. For `auth_method` `url_path` give a path relative to `base_api_url` (such as `/me`); the request joins `base_api_url`, the token path and this value, so an absolute URL here would be appended to the base URL. For every other method give an absolute URL. Required unless `connection_id` supplies a stored test URL. URLs that resolve to internal addresses are rejected.
	TestURL Opt[string] `json:"test_url,omitzero"`
	// Base URL of the provider API. Used to build the request when `auth_method` is `url_path`.
	BaseAPIURL Opt[string] `json:"base_api_url,omitzero"`
	// Where the credential is placed. See the create request for each method. Defaults to `header`.
	AuthMethod CustomAPIAuthMethod `json:"auth_method,omitempty"`
	// Prefix for the `Authorization` header value when `auth_method` is `header`.
	AuthHeaderPrefix Opt[string] `json:"auth_header_prefix,omitzero"`
	// Path template for `auth_method` `url_path`.
	AuthURLPathTemplate Opt[string] `json:"auth_url_path_template,omitzero"`
	// Query parameter name for `auth_method` `query_param`.
	AuthQueryParamName Opt[string] `json:"auth_query_param_name,omitzero"`
	// Header name for `auth_method` `custom_header`.
	AuthCustomHeaderName Opt[string] `json:"auth_custom_header_name,omitzero"`
}

// Update custom API connector request
type ConnectorUpdateCustomAPIParams struct {
	// New connector name. The name is the connector's identity within the organization, so it must not collide with another custom API connector.
	Name Opt[string] `json:"name,omitzero"`
	// Base URL of the provider API.
	BaseAPIURL Opt[string] `json:"base_api_url,omitzero"`
	// Replacement credential. Omitted or blank values keep the stored credential and leave `refresh_token` untouched; they are rejected with 422 when `base_api_url` or `test_url` moves to an origin the stored credential was not entered for. Stored encrypted and never returned.
	AccessToken Opt[string] `json:"access_token,omitzero"`
	// Replacement refresh token, applied only together with a non-empty `access_token`; sent on its own it changes nothing. Omit it to keep the stored refresh token, except when the update moves the connector to a new origin: then the stored refresh token is dropped. An empty string sent with a new `access_token` stores an empty refresh token.
	RefreshToken Opt[string] `json:"refresh_token,omitzero"`
	// Where the credential is placed on provider requests. See the create request for each method.
	AuthMethod CustomAPIAuthMethod `json:"auth_method,omitempty"`
	// Prefix for the `Authorization` header value when `auth_method` is `header`.
	AuthHeaderPrefix Opt[string] `json:"auth_header_prefix,omitzero"`
	// Path template for `auth_method` `url_path`. `{token}` is replaced with the credential.
	AuthURLPathTemplate Opt[string] `json:"auth_url_path_template,omitzero"`
	// Query parameter name for `auth_method` `query_param`.
	AuthQueryParamName Opt[string] `json:"auth_query_param_name,omitzero"`
	// Header name for `auth_method` `custom_header`. Reserved headers are rejected.
	AuthCustomHeaderName Opt[string] `json:"auth_custom_header_name,omitzero"`
	// URL the connector test fetches. A path relative to `base_api_url` (such as `/me`) for `auth_method` `url_path`; an absolute URL for every other method.
	TestURL Opt[string] `json:"test_url,omitzero"`
	// Free-form description shown in the dashboard.
	Description Opt[string] `json:"description,omitzero"`
}

// Update connector request
type ConnectorUpdateParams struct {
	// Replacement access policy.
	AccessPolicy AccessPolicyParams `json:"access_policy"`
}

type CreatedToken struct {
	Description *string    `json:"description,omitempty"`
	ExpiresAt   *time.Time `json:"expires_at,omitempty"`
	// The token's id, which `DELETE /v1/tokens/{token_id}` takes. Deleting a root's id revokes it and every token minted from it. For a minted child, deleting it revokes that child and any tokens minted from it without affecting its parent or siblings.
	ID string `json:"id"`
	// Shown once.
	Token string `json:"token"`
}

// Sprites are being created faster than the organization's plan allows
type CreationRateLimitError struct {
	Message           string  `json:"message"`
	Limit             int64   `json:"limit"`
	WindowSeconds     int64   `json:"window_seconds"`
	RetryAfterSeconds int64   `json:"retry_after_seconds"`
	Tier              string  `json:"tier"`
	UpgradeAvailable  *bool   `json:"upgrade_available,omitempty"`
	UpgradeMessage    *string `json:"upgrade_message,omitempty"`
	UpgradeURL        *string `json:"upgrade_url,omitempty"`
}

func (e *CreationRateLimitError) Error() string {
	return "sprites: " + e.Message
}

type CustomAPIAuthMethod string

const (
	CustomAPIAuthMethodHeader       CustomAPIAuthMethod = "header"
	CustomAPIAuthMethodURLPath      CustomAPIAuthMethod = "url_path"
	CustomAPIAuthMethodQueryParam   CustomAPIAuthMethod = "query_param"
	CustomAPIAuthMethodCustomHeader CustomAPIAuthMethod = "custom_header"
)

// Custom API connector test response
type CustomAPITestResponse struct {
	// Test outcome.
	Result CustomAPITestResult `json:"result"`
}

// Custom API connector test result
type CustomAPITestResult struct {
	// `ok` when the test URL answered with a 2xx status. Credential and validation failures are reported as `error` inside a 200 response.
	Status CustomAPITestStatus `json:"status"`
	// Human-readable outcome, such as the HTTP status the provider returned.
	Message string `json:"message"`
	// Round-trip time of the test request. Null when no request was sent.
	LatencyMs *int64 `json:"latency_ms,omitempty"`
}

type CustomAPITestStatus string

const (
	CustomAPITestStatusOk    CustomAPITestStatus = "ok"
	CustomAPITestStatusError CustomAPITestStatus = "error"
)

// The range is complete. Resume from `until_ms + 1`.
type EgressAuditStatusEvent struct {
	SinceMs *int64 `json:"since_ms,omitempty"`
	UntilMs *int64 `json:"until_ms,omitempty"`
}

// One strict-egress audit record, with the fields its host wrote.
type EgressEvent struct {
	// When the record was received, in Unix milliseconds.
	AtMs int64 `json:"at_ms"`
	// A record that was not a JSON object, as text.
	Data *string `json:"data,omitempty"`
}

type ExecKillParams struct {
	// Default `TERM`.
	Signal Signal `json:"signal,omitempty"`
}

type ExecKillResponse struct {
	Signal *string `json:"signal,omitempty"`
}

// Output as it arrives: text, or base64 if the request set `output_encoding`. Each event's `data` is encoded on its own.
type ExecOutputEvent struct {
	Data string `json:"data"`
	// `base64` when `data` is base64. Absent for text.
	Encoding *string `json:"encoding,omitempty"`
	// `data` had bytes that aren't valid UTF-8; each invalid sequence was replaced with U+FFFD. Absent otherwise.
	Lossy *bool               `json:"lossy,omitempty"`
	Type  ExecOutputEventType `json:"type"`
}

type ExecOutputEventType string

const (
	ExecOutputEventTypeStdout ExecOutputEventType = "stdout"
	ExecOutputEventTypeStderr ExecOutputEventType = "stderr"
)

type ExecRequestOutputEncoding string

const (
	ExecRequestOutputEncodingText   ExecRequestOutputEncoding = "text"
	ExecRequestOutputEncodingBase64 ExecRequestOutputEncoding = "base64"
)

// The final event: the command's exit status and collected output. A command still running at `timeout_ms` is killed and the stream ends with an `exec_timeout` error instead.
type ExecResultEvent struct {
	Argv []string `json:"argv,omitempty"`
	// `base64` when `stdout` and `stderr` are base64. Absent for text.
	Encoding   *string `json:"encoding,omitempty"`
	ExitStatus *int64  `json:"exit_status,omitempty"`
	// `stdout` or `stderr` had bytes that aren't valid UTF-8; each invalid sequence was replaced with U+FFFD. Absent otherwise.
	Lossy  *bool   `json:"lossy,omitempty"`
	Name   *string `json:"name,omitempty"`
	Ref    *string `json:"ref,omitempty"`
	Stderr *string `json:"stderr,omitempty"`
	Stdout *string `json:"stdout,omitempty"`
	// `stdout` or `stderr` here was cut at `max_output_bytes`. The `stdout` and `stderr` events carry all the output; if `stream` was `false`, the rest was dropped.
	Truncated *bool `json:"truncated,omitempty"`
}

// A command to run. Pass `argv` or `command`, not both.
type ExecRunParams struct {
	// The program and its arguments.
	Argv Opt[[]string] `json:"argv,omitzero"`
	// A shell command, run with `/bin/sh -lc`.
	Command Opt[string] `json:"command,omitzero"`
	// Environment variables.
	Env Opt[map[string]string] `json:"env,omitzero"`
	// Working directory.
	Dir Opt[string] `json:"dir,omitzero"`
	// Run as this user instead of the image's default user: a user name, a uid, or `user:group`. A user the image doesn't have fails the command.
	User Opt[string] `json:"user,omitzero"`
	// Allocate a terminal.
	Tty Opt[bool] `json:"tty,omitzero"`
	// Kill the command after this many milliseconds. Default 30000 (30 seconds), at most 600000 (10 minutes).
	TimeoutMs Opt[int64] `json:"timeout_ms,omitzero"`
	// Keep at most this many bytes each of stdout and stderr in the final `exec` event. Default 1048576 (1 MiB), at most 10485760 (10 MiB). The `stdout` and `stderr` events carry all the output; with `stream` set to `false`, output past the limit is dropped.
	MaxOutputBytes Opt[int64] `json:"max_output_bytes,omitzero"`
	// How `stdout` and `stderr` are sent. `text`, the default, replaces bytes that aren't valid UTF-8 and marks the event `lossy`. `base64` sends the exact bytes.
	OutputEncoding ExecRequestOutputEncoding `json:"output_encoding,omitempty"`
	// `false` leaves out the `stdout` and `stderr` events. Default true.
	Stream Opt[bool] `json:"stream,omitzero"`
}

// A session.
type ExecSession struct {
	// The session ID, which `kill` takes. Reconnecting takes it too, except for a command run with `POST /exec`.
	ID string `json:"id"`
	// The command line, with its arguments joined by spaces.
	Command string `json:"command"`
	// Whether the session has a terminal.
	Tty bool `json:"tty"`
	// The working directory the command was given, or null if none was.
	Workdir *string   `json:"workdir,omitempty"`
	Created time.Time `json:"created"`
	// Creation time in Unix milliseconds. A Sprites 1 Sprite leaves it out.
	CreatedAtMs *int64 `json:"created_at_ms,omitempty"`
	// Whether the command is still running. On a Sprites 1 Sprite, whether the session has recent output or attached clients.
	IsActive bool `json:"is_active"`
}

// Exec sessions open on the Sprite.
type ExecSessionList struct {
	Count    int64         `json:"count"`
	Sessions []ExecSession `json:"sessions"`
}

// The command was accepted.
type ExecStatusEvent struct {
	Argv   []string `json:"argv,omitempty"`
	Name   *string  `json:"name,omitempty"`
	Ref    *string  `json:"ref,omitempty"`
	Status *string  `json:"status,omitempty"`
}

type FileWriteParams struct {
	// Absolute path, or relative to `workingDir`.
	Path string `json:"path"`
	// Base for a relative `path`.
	WorkingDir Opt[string] `json:"workingDir,omitzero"`
	// Octal mode. Default `0644`.
	Mode Opt[string] `json:"mode,omitzero"`
	// Create missing directories. Default true.
	MkdirParents Opt[bool] `json:"mkdirParents,omitzero"`
}

func (p FileWriteParams) query() url.Values {
	q := url.Values{}
	q.Set("path", p.Path)
	if v, ok := p.WorkingDir.Get(); ok {
		q.Set("workingDir", v)
	}
	if v, ok := p.Mode.Get(); ok {
		q.Set("mode", v)
	}
	if v, ok := p.MkdirParents.Get(); ok {
		q.Set("mkdirParents", strconv.FormatBool(v))
	}
	return q
}

// The final event: the new Sprite.
type ForkEvent struct {
	Sprite     *Sprite `json:"sprite,omitempty"`
	SpriteName *string `json:"sprite_name,omitempty"`
}

// The written file.
type FsWriteResponse struct {
	// Octal, such as `0644`.
	Mode string `json:"mode"`
	Path string `json:"path"`
	// Bytes written.
	Size int64 `json:"size"`
}

// An imported OCI image.
type ImageData struct {
	ID       *string `json:"id,omitempty"`
	ImageURL *string `json:"image_url,omitempty"`
	Digest   *string `json:"digest,omitempty"`
	// For example `linux/amd64`.
	Platform *string `json:"platform,omitempty"`
	// `public` or `private`.
	Visibility *string `json:"visibility,omitempty"`
	// `pending`, `building`, `ready`, or `failed`.
	Status *string `json:"status,omitempty"`
	// The import's current step.
	Stage *string `json:"stage,omitempty"`
	// Bytes the image stores, once measured.
	StoredBytes *int64 `json:"stored_bytes,omitempty"`
	// Why the import failed.
	LastError *string `json:"last_error,omitempty"`
	// Unix milliseconds.
	CreatedAt *int64 `json:"created_at,omitempty"`
	// Unix milliseconds.
	UpdatedAt *int64 `json:"updated_at,omitempty"`
	// For an image the organization holds: the refs it used that resolved to the image.
	Aliases []string `json:"aliases,omitempty"`
	// For an image the organization holds: what references it, by kind.
	References *ImageReferences `json:"references,omitempty"`
	// For an image the organization holds: when it first held the image, in Unix milliseconds.
	Since *int64 `json:"since,omitempty"`
	// For an image the organization holds, until its size is measured: the bytes reserved for it.
	ReservedBytes *int64 `json:"reserved_bytes,omitempty"`
}

type ImageReferences struct {
	Holding                *int64 `json:"holding,omitempty"`
	Sprites                *int64 `json:"sprites,omitempty"`
	RetainedDeletedSprites *int64 `json:"retained_deleted_sprites,omitempty"`
	CheckpointsAndForks    *int64 `json:"checkpoints_and_forks,omitempty"`
	DerivedImages          *int64 `json:"derived_images,omitempty"`
	Pins                   *int64 `json:"pins,omitempty"`
}

// Give `duration_ms` or `until_ms`.
type KeepAwakeAcquireParams struct {
	// Hold for this long from now, at most 3600000; longer fails with `invalid_keep_awake_duration`.
	DurationMs Opt[int64] `json:"duration_ms,omitzero"`
	// Hold until this Unix time in milliseconds, at most an hour ahead.
	UntilMs Opt[int64] `json:"until_ms,omitzero"`
}

// A Sprite's keep-awake lease and idle policy.
type KeepAwakeLease struct {
	// Whether the Sprite stops when idle, warm or suspended; false keeps it running.
	AutoIdle bool `json:"auto_idle"`
	// How long it stays running once idle.
	IdleTimeoutMs int64 `json:"idle_timeout_ms"`
	// When the lease ends, in Unix milliseconds. Null when none is held.
	KeepAwakeUntilMs *int64 `json:"keep_awake_until_ms,omitempty"`
	// The longest lease one request can take.
	MaxKeepAwakeMs int64 `json:"max_keep_awake_ms"`
}

// Matches Sprites that carry every label.
type LabelSelector struct {
	LabelsAll []string `json:"labels_all,omitempty"`
}

// ToParams converts LabelSelector to the LabelSelectorParams that sends it back.
func (r LabelSelector) ToParams() LabelSelectorParams {
	var p LabelSelectorParams
	if !isZero(r.LabelsAll) {
		p.LabelsAll = Some(r.LabelsAll)
	}
	return p
}

// Matches Sprites that carry every label.
type LabelSelectorParams struct {
	LabelsAll Opt[[]string] `json:"labels_all,omitzero"`
}

// One line of output.
type LogEvent struct {
	AtMs    *int64  `json:"at_ms,omitempty"`
	Data    *string `json:"data,omitempty"`
	Service *string `json:"service,omitempty"`
	Stream  *string `json:"stream,omitempty"`
}

// `following` while a follow is open, then `complete` or `timeout`.
type LogsStatusEvent struct {
	ID      *string               `json:"id,omitempty"`
	Service *string               `json:"service,omitempty"`
	Status  LogsStatusEventStatus `json:"status,omitempty"`
}

type LogsStatusEventStatus string

const (
	LogsStatusEventStatusFollowing LogsStatusEventStatus = "following"
	LogsStatusEventStatusComplete  LogsStatusEventStatus = "complete"
	LogsStatusEventStatusTimeout   LogsStatusEventStatus = "timeout"
)

// Every organization can set a policy. With no rules a Sprite reaches the internet. With rules, only what they allow resolves and connects over DNS, HTTP, and HTTPS. Forking a Sprite inherits its current network policy (egress rules) at fork time.
type NetworkPolicy struct {
	Rules []NetworkRule `json:"rules"`
}

// ToParams converts NetworkPolicy to the NetworkPolicySetParams that sends it back.
func (r NetworkPolicy) ToParams() NetworkPolicySetParams {
	var p NetworkPolicySetParams
	p.Rules = mapSlice(r.Rules, NetworkRule.ToParams)
	return p
}

type NetworkPolicyAuditParams struct {
	// Default 0.
	SinceMs Opt[int64] `json:"since_ms,omitzero"`
	// Default now.
	UntilMs Opt[int64] `json:"until_ms,omitzero"`
}

func (p NetworkPolicyAuditParams) query() url.Values {
	q := url.Values{}
	if v, ok := p.SinceMs.Get(); ok {
		q.Set("since_ms", strconv.FormatInt(v, 10))
	}
	if v, ok := p.UntilMs.Get(); ok {
		q.Set("until_ms", strconv.FormatInt(v, 10))
	}
	return q
}

// Every organization can set a policy. With no rules a Sprite reaches the internet. With rules, only what they allow resolves and connects over DNS, HTTP, and HTTPS. Forking a Sprite inherits its current network policy (egress rules) at fork time.
type NetworkPolicySetParams struct {
	Rules []NetworkRuleParams `json:"rules"`
}

// One of: a domain rule (`domain`, `action`, optional `methods` and `paths`), a preset (`include`), or an address rule (`address`, `protocol`, `port`).
type NetworkRule struct {
	Action NetworkRuleAction `json:"action,omitempty"`
	// Public IPv4 address, CIDR, or DNS name.
	Address *string `json:"address,omitempty"`
	// `api.example.com`, `*.example.com`, or `*`.
	Domain *string `json:"domain,omitempty"`
	// A curated preset; `defaults` is all of them.
	Include NetworkRuleInclude `json:"include,omitempty"`
	Methods []string           `json:"methods,omitempty"`
	// `/a/b` exact, `/a/*` and below. Where any rule for a host names paths, a request path with an encoded slash (`%2F`) is denied.
	Paths []string `json:"paths,omitempty"`
	// Not 53. Omitted for `icmp`.
	Port     *int64              `json:"port,omitempty"`
	Protocol NetworkRuleProtocol `json:"protocol,omitempty"`
}

// ToParams converts NetworkRule to the NetworkRuleParams that sends it back.
func (r NetworkRule) ToParams() NetworkRuleParams {
	var p NetworkRuleParams
	p.Action = r.Action
	if r.Address != nil {
		p.Address = Some(*r.Address)
	}
	if r.Domain != nil {
		p.Domain = Some(*r.Domain)
	}
	p.Include = r.Include
	if !isZero(r.Methods) {
		p.Methods = Some(r.Methods)
	}
	if !isZero(r.Paths) {
		p.Paths = Some(r.Paths)
	}
	if r.Port != nil {
		p.Port = Some(*r.Port)
	}
	p.Protocol = r.Protocol
	return p
}

type NetworkRuleAction string

const (
	NetworkRuleActionAllow NetworkRuleAction = "allow"
	NetworkRuleActionDeny  NetworkRuleAction = "deny"
)

type NetworkRuleInclude string

const (
	NetworkRuleIncludeAIAPIs              NetworkRuleInclude = "ai-apis"
	NetworkRuleIncludePackageRegistries   NetworkRuleInclude = "package-registries"
	NetworkRuleIncludeOsPackages          NetworkRuleInclude = "os-packages"
	NetworkRuleIncludeSourceHosting       NetworkRuleInclude = "source-hosting"
	NetworkRuleIncludeContainerRegistries NetworkRuleInclude = "container-registries"
	NetworkRuleIncludeCloudAPIs           NetworkRuleInclude = "cloud-apis"
	NetworkRuleIncludeFly                 NetworkRuleInclude = "fly"
	NetworkRuleIncludeTelemetry           NetworkRuleInclude = "telemetry"
	NetworkRuleIncludeSchemas             NetworkRuleInclude = "schemas"
	NetworkRuleIncludeDefaults            NetworkRuleInclude = "defaults"
)

// One of: a domain rule (`domain`, `action`, optional `methods` and `paths`), a preset (`include`), or an address rule (`address`, `protocol`, `port`).
type NetworkRuleParams struct {
	Action NetworkRuleAction `json:"action,omitempty"`
	// Public IPv4 address, CIDR, or DNS name.
	Address Opt[string] `json:"address,omitzero"`
	// `api.example.com`, `*.example.com`, or `*`.
	Domain Opt[string] `json:"domain,omitzero"`
	// A curated preset; `defaults` is all of them.
	Include NetworkRuleInclude `json:"include,omitempty"`
	Methods Opt[[]string]      `json:"methods,omitzero"`
	// `/a/b` exact, `/a/*` and below. Where any rule for a host names paths, a request path with an encoded slash (`%2F`) is denied.
	Paths Opt[[]string] `json:"paths,omitzero"`
	// Not 53. Omitted for `icmp`.
	Port     Opt[int64]          `json:"port,omitzero"`
	Protocol NetworkRuleProtocol `json:"protocol,omitempty"`
}

type NetworkRuleProtocol string

const (
	NetworkRuleProtocolTCP  NetworkRuleProtocol = "tcp"
	NetworkRuleProtocolUDP  NetworkRuleProtocol = "udp"
	NetworkRuleProtocolIcmp NetworkRuleProtocol = "icmp"
)

// OAuth authorization response
type OAuthAuthorizeResponse struct {
	// Provider URL where the user grants access.
	AuthorizeURL string `json:"authorize_url"`
	// State value that must be sent back to the callback.
	State string `json:"state"`
	// When the authorization URL expires, for providers whose URLs do
	ExpiresAt *time.Time `json:"expires_at,omitempty"`
}

// Lines an operation may send before its result: `image_status` (progress importing the Sprite's image) and `sprite_suspended` (a warm stop saved the runtime).
type OperationProgressEvent struct {
	Image *ImageData                 `json:"image,omitempty"`
	Type  OperationProgressEventType `json:"type"`
}

type OperationProgressEventType string

const (
	OperationProgressEventTypeImageStatus     OperationProgressEventType = "image_status"
	OperationProgressEventTypeSpriteSuspended OperationProgressEventType = "sprite_suspended"
)

type OrganizationSettings struct {
	Settings OrganizationSettingsSettings `json:"settings"`
}

type OrganizationSettingsSettings struct {
	// Default `release`.
	ReleaseChannel *string `json:"release_channel,omitempty"`
	// Feature flags in effect for the organization, sorted. Disabled flags are omitted.
	EnabledFeatures []string `json:"enabled_features,omitempty"`
}

type Pagination struct {
	// Pass as `page_token` for the next page.
	NextPageToken *string `json:"next_page_token,omitempty"`
	PageSize      *int64  `json:"page_size,omitempty"`
}

// Metadata whose keys depend on the connector's provider
type ProviderInfo map[string]any

// Connector provider note
type ProviderNote struct {
	// Note title.
	Title *string `json:"title,omitempty"`
	// Note body. Backticks mark inline code.
	Body string `json:"body"`
}

// The Sprite restarted from the checkpoint.
type RestoreEvent struct {
	VM *VM `json:"vm,omitempty"`
}

// A named service, with where it is reached when the response says. It needs an endpoint, a process, or both. Names are lowercase letters, digits, and `-`, without `--` or a `sprite` prefix; up to 32 per Sprite. Every Sprite has an `http` service on port 8080 that serves its URL. Responses show unset fields as null.
type Service struct {
	// Shown in discovery. Explain the protocol, with request and response examples, for other agents.
	Description *string `json:"description,omitempty"`
	// Default `running`.
	DesiredState ServiceDesiredState `json:"desired_state,omitempty"`
	// Where the service listens. Other Sprites reach it with a grant.
	Endpoint *ServiceEndpoint `json:"endpoint,omitempty"`
	// Services to start first.
	Needs []string `json:"needs,omitempty"`
	// What to run: `argv` or `shell`.
	Process *ServiceProcess `json:"process,omitempty"`
	// Default `always`.
	Restart ServiceRestart `json:"restart,omitempty"`
	// Time between `stop_signal` and SIGKILL. Default 10000, at most 20000; larger values read back as 20000.
	StopGraceMs *int64 `json:"stop_grace_ms,omitempty"`
	// Signal sent first on stop: `SIGTERM` (default), `SIGINT`, `SIGQUIT`, `SIGHUP`, `SIGUSR1`, or `SIGUSR2`. The `SIG` prefix and case are optional.
	StopSignal *string `json:"stop_signal,omitempty"`
	// The service's own public address, for HTTP services in single-sprite responses.
	PublicURL *string `json:"public_url,omitempty"`
	// `public` when the public URL answers anonymously, because a service grant admits the `sprite_public_internet` source; `authenticated` when it needs sprite URL auth; `internal` for TCP, which has no public URL. Single-sprite responses only.
	Exposure ServiceExposure `json:"exposure,omitempty"`
	// How other sprites in the organization call it, subject to a service grant. Single-sprite responses only.
	InternalURL *string `json:"internal_url,omitempty"`
	// The service grants that reach it. Single-sprite responses only.
	Grants []ServiceAccessGrant `json:"grants,omitempty"`
}

// A service grant that reaches a service, with the source it admits
type ServiceAccessGrant struct {
	ID     string             `json:"id"`
	Scope  string             `json:"scope"`
	Source ServiceGrantSource `json:"source"`
}

// The service action completed.
type ServiceControlEvent struct {
	Action ServiceControlEventAction `json:"action,omitempty"`
	// The Sprite's ref.
	ID *string `json:"id,omitempty"`
	// The service.
	Name   *string                   `json:"name,omitempty"`
	Result ServiceControlEventResult `json:"result,omitempty"`
}

type ServiceControlEventAction string

const (
	ServiceControlEventActionStart   ServiceControlEventAction = "start"
	ServiceControlEventActionStop    ServiceControlEventAction = "stop"
	ServiceControlEventActionRestart ServiceControlEventAction = "restart"
)

type ServiceControlEventResult map[string]any

// A named service. It needs an endpoint, a process, or both. Names are lowercase letters, digits, and `-`, without `--` or a `sprite` prefix; up to 32 per Sprite. Every Sprite has an `http` service on port 8080 that serves its URL. Responses show unset fields as null.
type ServiceDefinition struct {
	// Shown in discovery. Explain the protocol, with request and response examples, for other agents.
	Description *string `json:"description,omitempty"`
	// Default `running`.
	DesiredState ServiceDesiredState `json:"desired_state,omitempty"`
	// Where the service listens. Other Sprites reach it with a grant.
	Endpoint *ServiceEndpoint `json:"endpoint,omitempty"`
	// Services to start first.
	Needs []string `json:"needs,omitempty"`
	// What to run: `argv` or `shell`.
	Process *ServiceProcess `json:"process,omitempty"`
	// Default `always`.
	Restart ServiceRestart `json:"restart,omitempty"`
	// Time between `stop_signal` and SIGKILL. Default 10000, at most 20000; larger values read back as 20000.
	StopGraceMs *int64 `json:"stop_grace_ms,omitempty"`
	// Signal sent first on stop: `SIGTERM` (default), `SIGINT`, `SIGQUIT`, `SIGHUP`, `SIGUSR1`, or `SIGUSR2`. The `SIG` prefix and case are optional.
	StopSignal *string `json:"stop_signal,omitempty"`
}

// ToParams converts ServiceDefinition to the ServiceDefinitionParams that sends it back.
func (r ServiceDefinition) ToParams() ServiceDefinitionParams {
	var p ServiceDefinitionParams
	if r.Description != nil {
		p.Description = Some(*r.Description)
	}
	p.DesiredState = r.DesiredState
	if r.Endpoint != nil {
		p.Endpoint = Some(r.Endpoint.ToParams())
	}
	if !isZero(r.Needs) {
		p.Needs = Some(r.Needs)
	}
	if r.Process != nil {
		p.Process = Some(r.Process.ToParams())
	}
	p.Restart = r.Restart
	if r.StopGraceMs != nil {
		p.StopGraceMs = Some(*r.StopGraceMs)
	}
	if r.StopSignal != nil {
		p.StopSignal = Some(*r.StopSignal)
	}
	return p
}

// A named service. It needs an endpoint, a process, or both. Names are lowercase letters, digits, and `-`, without `--` or a `sprite` prefix; up to 32 per Sprite. Every Sprite has an `http` service on port 8080 that serves its URL. Responses show unset fields as null.
type ServiceDefinitionParams struct {
	// Shown in discovery. Explain the protocol, with request and response examples, for other agents.
	Description Opt[string] `json:"description,omitzero"`
	// Default `running`.
	DesiredState ServiceDesiredState `json:"desired_state,omitempty"`
	// Where the service listens. Other Sprites reach it with a grant.
	Endpoint Opt[ServiceEndpointParams] `json:"endpoint,omitzero"`
	// Services to start first.
	Needs Opt[[]string] `json:"needs,omitzero"`
	// What to run: `argv` or `shell`.
	Process Opt[ServiceProcessParams] `json:"process,omitzero"`
	// Default `always`.
	Restart ServiceRestart `json:"restart,omitempty"`
	// Time between `stop_signal` and SIGKILL. Default 10000, at most 20000; larger values read back as 20000.
	StopGraceMs Opt[int64] `json:"stop_grace_ms,omitzero"`
	// Signal sent first on stop: `SIGTERM` (default), `SIGINT`, `SIGQUIT`, `SIGHUP`, `SIGUSR1`, or `SIGUSR2`. The `SIG` prefix and case are optional.
	StopSignal Opt[string] `json:"stop_signal,omitzero"`
}

type ServiceDesiredState string

const (
	ServiceDesiredStateRunning ServiceDesiredState = "running"
	ServiceDesiredStateStopped ServiceDesiredState = "stopped"
)

// Where the service listens
type ServiceEndpoint struct {
	Port     *int64          `json:"port,omitempty"`
	Protocol ServiceProtocol `json:"protocol,omitempty"`
}

// ToParams converts ServiceEndpoint to the ServiceEndpointParams that sends it back.
func (r ServiceEndpoint) ToParams() ServiceEndpointParams {
	var p ServiceEndpointParams
	if r.Port != nil {
		p.Port = Some(*r.Port)
	}
	p.Protocol = r.Protocol
	return p
}

// Where the service listens
type ServiceEndpointParams struct {
	Port     Opt[int64]      `json:"port,omitzero"`
	Protocol ServiceProtocol `json:"protocol,omitempty"`
}

type ServiceExposure string

const (
	ServiceExposurePublic        ServiceExposure = "public"
	ServiceExposureAuthenticated ServiceExposure = "authenticated"
	ServiceExposureInternal      ServiceExposure = "internal"
)

type ServiceGrant struct {
	// Unix milliseconds.
	CreatedAt   *int64            `json:"created_at,omitempty"`
	Description *string           `json:"description,omitempty"`
	ID          *string           `json:"id,omitempty"`
	Scope       ServiceGrantScope `json:"scope,omitempty"`
	ServiceName *string           `json:"service_name,omitempty"`
	Source      *LabelSelector    `json:"source,omitempty"`
	SourceRef   *string           `json:"source_ref,omitempty"`
	Target      *LabelSelector    `json:"target,omitempty"`
	TargetRef   *string           `json:"target_ref,omitempty"`
	// Unix milliseconds.
	UpdatedAt *int64 `json:"updated_at,omitempty"`
}

type ServiceGrantDeletedEvent struct {
	// Unix milliseconds.
	CreatedAt   *int64            `json:"created_at,omitempty"`
	Description *string           `json:"description,omitempty"`
	ID          *string           `json:"id,omitempty"`
	Scope       ServiceGrantScope `json:"scope,omitempty"`
	ServiceName *string           `json:"service_name,omitempty"`
	Source      *LabelSelector    `json:"source,omitempty"`
	SourceRef   *string           `json:"source_ref,omitempty"`
	Target      *LabelSelector    `json:"target,omitempty"`
	TargetRef   *string           `json:"target_ref,omitempty"`
	// Unix milliseconds.
	UpdatedAt *int64 `json:"updated_at,omitempty"`
}

type ServiceGrantEvent struct {
	// Unix milliseconds.
	CreatedAt   *int64            `json:"created_at,omitempty"`
	Description *string           `json:"description,omitempty"`
	ID          *string           `json:"id,omitempty"`
	Scope       ServiceGrantScope `json:"scope,omitempty"`
	ServiceName *string           `json:"service_name,omitempty"`
	Source      *LabelSelector    `json:"source,omitempty"`
	SourceRef   *string           `json:"source_ref,omitempty"`
	Target      *LabelSelector    `json:"target,omitempty"`
	TargetRef   *string           `json:"target_ref,omitempty"`
	// Unix milliseconds.
	UpdatedAt *int64 `json:"updated_at,omitempty"`
}

type ServiceGrantList struct {
	Data ServiceGrantListData `json:"data"`
}

type ServiceGrantListData struct {
	// Grants the Sprite may call through.
	Source []ServiceGrant `json:"source"`
	// Grants that let others call the Sprite.
	Target []ServiceGrant `json:"target"`
}

type ServiceGrantListParams struct {
	// Only grants for this service.
	ServiceName Opt[string] `json:"service_name,omitzero"`
	// Search.
	Q Opt[string] `json:"q,omitzero"`
	// At most 100.
	PageSize Opt[int64] `json:"page_size,omitzero"`
	// `next_page_token` from the previous page.
	PageToken Opt[string] `json:"page_token,omitzero"`
}

func (p ServiceGrantListParams) query() url.Values {
	q := url.Values{}
	if v, ok := p.ServiceName.Get(); ok {
		q.Set("service_name", v)
	}
	if v, ok := p.Q.Get(); ok {
		q.Set("q", v)
	}
	if v, ok := p.PageSize.Get(); ok {
		q.Set("page_size", strconv.FormatInt(v, 10))
	}
	if v, ok := p.PageToken.Get(); ok {
		q.Set("page_token", v)
	}
	return q
}

type ServiceGrantPage struct {
	Data       []ServiceGrant `json:"data"`
	Pagination *Pagination    `json:"pagination,omitempty"`
}

// Lets source Sprites call one service on target Sprites. `service_name` is one of your services or a lifecycle capability: `sprite.exec`, `.start`, `.stop`, `.create`, `.checkpoint`, `.restore`, `.fork`, or `.destroy`. Use `source`/`target` label selectors.
type ServiceGrantParams struct {
	Description Opt[string]         `json:"description,omitzero"`
	ID          Opt[string]         `json:"id,omitzero"`
	ServiceName Opt[string]         `json:"service_name,omitzero"`
	Source      LabelSelectorParams `json:"source,omitzero"`
	Target      LabelSelectorParams `json:"target,omitzero"`
}

type ServiceGrantResponse struct {
	Data ServiceGrant `json:"data"`
}

type ServiceGrantScope string

const (
	ServiceGrantScopeOrg ServiceGrantScope = "org"
)

// The callers a service grant admits
type ServiceGrantSource struct {
	LabelsAll []string `json:"labels_all,omitempty"`
}

type ServiceLogsParams struct {
	// Keep the stream open for new lines.
	Follow Opt[bool] `json:"follow,omitzero"`
	// End a follow. Default 60000, at most 3600000.
	TimeoutMs Opt[int64] `json:"timeout_ms,omitzero"`
}

func (p ServiceLogsParams) query() url.Values {
	q := url.Values{}
	if v, ok := p.Follow.Get(); ok {
		q.Set("follow", strconv.FormatBool(v))
	}
	if v, ok := p.TimeoutMs.Get(); ok {
		q.Set("timeout_ms", strconv.FormatInt(v, 10))
	}
	return q
}

type ServiceMapResponse struct {
	// Services keyed by name.
	Data map[string]Service `json:"data"`
}

// What to run: `argv` or `shell`.
type ServiceProcess struct {
	Argv []string          `json:"argv,omitempty"`
	Cwd  *string           `json:"cwd,omitempty"`
	Env  map[string]string `json:"env,omitempty"`
	// Run as `/bin/sh -lc`.
	Shell *string `json:"shell,omitempty"`
}

// ToParams converts ServiceProcess to the ServiceProcessParams that sends it back.
func (r ServiceProcess) ToParams() ServiceProcessParams {
	var p ServiceProcessParams
	if !isZero(r.Argv) {
		p.Argv = Some(r.Argv)
	}
	if r.Cwd != nil {
		p.Cwd = Some(*r.Cwd)
	}
	if !isZero(r.Env) {
		p.Env = Some(r.Env)
	}
	if r.Shell != nil {
		p.Shell = Some(*r.Shell)
	}
	return p
}

// What to run: `argv` or `shell`.
type ServiceProcessParams struct {
	Argv Opt[[]string]          `json:"argv,omitzero"`
	Cwd  Opt[string]            `json:"cwd,omitzero"`
	Env  Opt[map[string]string] `json:"env,omitzero"`
	// Run as `/bin/sh -lc`.
	Shell Opt[string] `json:"shell,omitzero"`
}

type ServiceProtocol string

const (
	ServiceProtocolHTTP ServiceProtocol = "http"
	ServiceProtocolTCP  ServiceProtocol = "tcp"
)

// Every service definition, keyed by name; replaces the current set. The map may also be sent as the body itself.
type ServiceReplaceParams struct {
	Services Opt[map[string]ServiceDefinitionParams] `json:"services,omitzero"`
}

type ServiceResponse struct {
	Data ServiceStatus `json:"data"`
}

type ServiceRestart string

const (
	ServiceRestartAlways    ServiceRestart = "always"
	ServiceRestartOnFailure ServiceRestart = "on-failure"
	ServiceRestartNever     ServiceRestart = "never"
)

// A service with its runtime state.
type ServiceStatus struct {
	// Shown in discovery. Explain the protocol, with request and response examples, for other agents.
	Description *string `json:"description,omitempty"`
	// Default `running`.
	DesiredState ServiceDesiredState `json:"desired_state,omitempty"`
	// Where the service listens. Other Sprites reach it with a grant.
	Endpoint *ServiceStatusEndpoint `json:"endpoint,omitempty"`
	// Services to start first.
	Needs []string `json:"needs,omitempty"`
	// What to run: `argv` or `shell`.
	Process *ServiceProcess `json:"process,omitempty"`
	// Default `always`.
	Restart ServiceRestart `json:"restart,omitempty"`
	// Time between `stop_signal` and SIGKILL. Default 10000, at most 20000; larger values read back as 20000.
	StopGraceMs *int64 `json:"stop_grace_ms,omitempty"`
	// Signal sent first on stop: `SIGTERM` (default), `SIGINT`, `SIGQUIT`, `SIGHUP`, `SIGUSR1`, or `SIGUSR2`. The `SIG` prefix and case are optional.
	StopSignal *string `json:"stop_signal,omitempty"`
	// Whether it is running (`running`), its process, and the last `error`, such as `vm_not_running`.
	Runtime *ServiceStatusRuntime `json:"runtime,omitempty"`
	// The service's own public address, for HTTP services in single-sprite responses.
	PublicURL *string `json:"public_url,omitempty"`
	// `public` when the public URL answers anonymously, because a service grant admits the `sprite_public_internet` source; `authenticated` when it needs sprite URL auth; `internal` for TCP, which has no public URL. Single-sprite responses only.
	Exposure ServiceExposure `json:"exposure,omitempty"`
	// How other sprites in the organization call it, subject to a service grant. Single-sprite responses only.
	InternalURL *string `json:"internal_url,omitempty"`
	// The service grants that reach it. Single-sprite responses only.
	Grants []ServiceAccessGrant `json:"grants,omitempty"`
}

// Where the service listens. Other Sprites reach it with a grant.
type ServiceStatusEndpoint struct {
	Port     *int64          `json:"port,omitempty"`
	Protocol ServiceProtocol `json:"protocol,omitempty"`
}

// Whether the service is running, as the Sprite reports it.
type ServiceStatusRuntime struct {
	// Such as `running` or `stopped`.
	Status  *string `json:"status,omitempty"`
	Running *bool   `json:"running,omitempty"`
	// Whether its endpoint's port is listening, or for a service without an endpoint, whether it is running.
	Ready        *bool   `json:"ready,omitempty"`
	DesiredState *string `json:"desired_state,omitempty"`
	Restart      *string `json:"restart,omitempty"`
	// Whether restarts stopped after repeated failures.
	CircuitOpen      *bool  `json:"circuit_open,omitempty"`
	RestartCount     *int64 `json:"restart_count,omitempty"`
	RestartBackoffMs *int64 `json:"restart_backoff_ms,omitempty"`
	// Whether a restart is scheduled.
	RestartDue     *bool   `json:"restart_due,omitempty"`
	LastExitStatus *int64  `json:"last_exit_status,omitempty"`
	LastStopReason *string `json:"last_stop_reason,omitempty"`
	// Why its status is unknown, such as `vm_not_running` or `guest_status_unavailable`.
	Error *string `json:"error,omitempty"`
	// The error's cause, when there is one.
	Reason *string `json:"reason,omitempty"`
}

// Auth for a named HTTP service
type ServiceURLSettings struct {
	Auth URLAuth `json:"auth"`
}

// ToParams converts ServiceURLSettings to the ServiceURLSettingsParams that sends it back.
func (r ServiceURLSettings) ToParams() ServiceURLSettingsParams {
	var p ServiceURLSettingsParams
	p.Auth = r.Auth
	return p
}

// Auth for a named HTTP service
type ServiceURLSettingsParams struct {
	Auth URLAuth `json:"auth"`
}

type Signal string

const (
	SignalHUP  Signal = "HUP"
	SignalINT  Signal = "INT"
	SignalQUIT Signal = "QUIT"
	SignalKILL Signal = "KILL"
	SignalTERM Signal = "TERM"
)

// Sprites 2 only, when spend limits are on for the organization. Amounts are US cents at the public list price, before credits, for the current UTC month. Storage at rest does not count.
type SpendLimit struct {
	// The monthly limit; null for none.
	AmountCents *int64 `json:"amount_cents,omitempty"`
	// This month's estimated spend, updated every few minutes.
	MonthSpendCents  *int64     `json:"month_spend_cents,omitempty"`
	SpendEstimatedAt *time.Time `json:"spend_estimated_at,omitempty"`
	// The Sprite reached its limit this month and is stopped. Start, wake, exec and fork fail with 403 `sprite_spend_limit_reached` until an org admin raises the limit above the spend or removes it, or the month ends. A new month does not start the Sprite.
	Reached   *bool      `json:"reached,omitempty"`
	ReachedAt *time.Time `json:"reached_at,omitempty"`
}

// Sprites 2 only. Sets the Sprite's monthly limit in US cents (1 to 100000000) at the public list price, before credits; null removes it. Only org admins and unrestricted tokens can change it.
type SpendLimitRequest struct {
	AmountCents Opt[int64] `json:"amount_cents,omitzero"`
}

// A Sprite. Fields not described here are internal and may change.
type Sprite struct {
	AccessPolicy *SpriteAccessPolicy `json:"access_policy,omitempty"`
	Config       *SpriteConfig       `json:"config,omitempty"`
	CreatedAt    *time.Time          `json:"created_at,omitempty"`
	// Creation time in Unix milliseconds.
	CreatedAtMs *int64 `json:"created_at_ms,omitempty"`
	// Checkpoint the filesystem was last restored from.
	CurrentCheckpointID *string `json:"current_checkpoint_id,omitempty"`
	// Your own grouping ID.
	ExternalGroupID *string `json:"external_group_id,omitempty"`
	// Sprite ID.
	ID *string `json:"id,omitempty"`
	// Up to 64. Match grants, tokens, and lists.
	Labels []string `json:"labels,omitempty"`
	// The last runtime failure, if any.
	LastError *string `json:"last_error,omitempty"`
	// Why the Sprite's image failed, or for `system_init_failed` why its init could not start (with systemd's last console lines), while that is its last error.
	LastErrorMessage *string `json:"last_error_message,omitempty"`
	// Name within the organization.
	Name string `json:"name"`
	// Organization slug.
	Organization *string `json:"organization,omitempty"`
	// Reference to the Sprite, such as `default/my-dev-sprite`.
	Ref *string `json:"ref,omitempty"`
	// Named services, keyed by name.
	Services map[string]Service `json:"services,omitempty"`
	// `running`, `warm` (stopped with its runtime kept), `suspended` (stopped with its memory in its disk; the next start resumes it), `cold` (stopped; filesystem only), `error`, or `deleting`.
	Status     *string     `json:"status,omitempty"`
	StopReason *StopReason `json:"stop_reason,omitempty"`
	UpdatedAt  *time.Time  `json:"updated_at,omitempty"`
	// Last update in Unix milliseconds.
	UpdatedAtMs *int64 `json:"updated_at_ms,omitempty"`
	// Public URL serving the `http` service.
	URL         *string      `json:"url,omitempty"`
	URLSettings *URLSettings `json:"url_settings,omitempty"`
}

// Labels a token's policy must carry to reach the Sprite.
type SpriteAccessPolicy struct {
	RequiredLabels []string `json:"required_labels,omitempty"`
}

// ToParams converts SpriteAccessPolicy to the SpriteAccessPolicyParams that sends it back.
func (r SpriteAccessPolicy) ToParams() SpriteAccessPolicyParams {
	var p SpriteAccessPolicyParams
	if !isZero(r.RequiredLabels) {
		p.RequiredLabels = Some(r.RequiredLabels)
	}
	return p
}

// Labels a token's policy must carry to reach the Sprite.
type SpriteAccessPolicyParams struct {
	RequiredLabels Opt[[]string] `json:"required_labels,omitzero"`
}

type SpriteBackend string

const (
	SpriteBackendSprites1 SpriteBackend = "sprites_1"
	SpriteBackendSprites2 SpriteBackend = "sprites_2"
)

// Image, resources, idle policy, and init.
type SpriteConfig struct {
	// What an idle Sprite does: one with no exec, shell, connection, or keep-awake lease open for `idle_timeout_ms`. `true` or `suspend` (the default) suspends it, so the next request finds its processes as they were; `warm` warm-stops it; `false` keeps it running until you stop it. One that cannot suspend, with an ephemeral disk, more than 16 GiB of memory, or in some cases a network policy, warm-stops instead. A change applies right away to a running Sprite, and at the next start to a stopped one.
	AutoIdle AutoIdle `json:"auto_idle,omitzero"`
	// True gives the Sprite an ephemeral disk: every cold start rebuilds it from the image, and its writes stay on the host running it. The Sprite keeps its identity when its disk starts over. A warm stop keeps the disk. A cold stop, idle eviction to cold, a host release, or a platform re-home rebuilds it. `max_disk_gb` is its size: 20 GiB by default, at most 100 GiB. Such a Sprite has no checkpoints and cannot be restored or forked. Those requests fail with 409 `ephemeral_disk`. Default false. Fixed at creation.
	EphemeralDisk *bool `json:"ephemeral_disk,omitempty"`
	// How long an idle Sprite stays running before it warm-stops or suspends, 10000 to 86400000. Null uses the default, 30000. A change applies right away to a running Sprite, and at the next start to a stopped one.
	IdleTimeoutMs *int64 `json:"idle_timeout_ms,omitempty"`
	// Create only, never stored or returned: base64 of `USER:PASSWORD` or `USER:TOKEN` for a private image's registry (the `auth` value in ~/.docker/config.json). Makes `image_visibility` `private`, keeping the image to your organization.
	ImageAuth *string `json:"image_auth,omitempty"`
	// OCI image with an explicit tag (not `latest`) or digest, such as `ubuntu:24.04`, pulled for `linux/amd64`. Defaults to the Sprites base image (Ubuntu with a `sprite` user, sudo, and common tools). Fixed at creation.
	ImageURL *string `json:"image_url,omitempty"`
	// `public`, or `private` for a Sprite created with `image_auth`.
	ImageVisibility *string `json:"image_visibility,omitempty"`
	// Whether the image's systemd runs as the Sprite's init. `auto` (the default) runs it when the image's command (Entrypoint and Cmd) is systemd, such as `/sbin/init`, and runs any other command as a process; `systemd` always runs it (the image's command, or `/sbin/init` when the image names none or a shell); `none` always runs the image's command as a process. With systemd as the init, `systemctl` and `journalctl` work, `reboot` restarts systemd in the same Sprite, and `poweroff` stops the Sprite; networking, DNS, and the root mount stay with the platform, so their units are masked. A start that fails because the image has no systemd, or because systemd exits while booting, fails with 422 `system_init_failed`, whose message says why and ends with systemd's last console lines. Can change at any time; takes effect at the next cold start.
	Init SpriteInit `json:"init,omitempty"`
	// vCPUs, 1 to 16. Default 8.
	MaxCPUs *int64 `json:"max_cpus,omitempty"`
	// Root filesystem in GiB, up to 1024 and no smaller than the image. Default 100. An ephemeral disk defaults to 20 and may be at most 100. Fixed at creation.
	MaxDiskGb *float64 `json:"max_disk_gb,omitempty"`
	// Memory in GiB. Fractional values up to 32 are supported. Default 8.
	MaxRAMGb *float64 `json:"max_ram_gb,omitempty"`
	// For example `linux/amd64`.
	Platform *string `json:"platform,omitempty"`
}

// ToParams converts SpriteConfig to the SpriteConfigParams that sends it back.
func (r SpriteConfig) ToParams() SpriteConfigParams {
	var p SpriteConfigParams
	p.AutoIdle = r.AutoIdle
	if r.EphemeralDisk != nil {
		p.EphemeralDisk = Some(*r.EphemeralDisk)
	}
	if r.IdleTimeoutMs != nil {
		p.IdleTimeoutMs = Some(*r.IdleTimeoutMs)
	}
	if r.ImageAuth != nil {
		p.ImageAuth = Some(*r.ImageAuth)
	}
	if r.ImageURL != nil {
		p.ImageURL = Some(*r.ImageURL)
	}
	p.Init = r.Init
	if r.MaxCPUs != nil {
		p.MaxCPUs = Some(*r.MaxCPUs)
	}
	if r.MaxDiskGb != nil {
		p.MaxDiskGb = Some(*r.MaxDiskGb)
	}
	if r.MaxRAMGb != nil {
		p.MaxRAMGb = Some(*r.MaxRAMGb)
	}
	return p
}

// Image, resources, idle policy, and init.
type SpriteConfigParams struct {
	// What an idle Sprite does: one with no exec, shell, connection, or keep-awake lease open for `idle_timeout_ms`. `true` or `suspend` (the default) suspends it, so the next request finds its processes as they were; `warm` warm-stops it; `false` keeps it running until you stop it. One that cannot suspend, with an ephemeral disk, more than 16 GiB of memory, or in some cases a network policy, warm-stops instead. A change applies right away to a running Sprite, and at the next start to a stopped one.
	AutoIdle AutoIdle `json:"auto_idle,omitzero"`
	// True gives the Sprite an ephemeral disk: every cold start rebuilds it from the image, and its writes stay on the host running it. The Sprite keeps its identity when its disk starts over. A warm stop keeps the disk. A cold stop, idle eviction to cold, a host release, or a platform re-home rebuilds it. `max_disk_gb` is its size: 20 GiB by default, at most 100 GiB. Such a Sprite has no checkpoints and cannot be restored or forked. Those requests fail with 409 `ephemeral_disk`. Default false. Fixed at creation.
	EphemeralDisk Opt[bool] `json:"ephemeral_disk,omitzero"`
	// How long an idle Sprite stays running before it warm-stops or suspends, 10000 to 86400000. Null uses the default, 30000. A change applies right away to a running Sprite, and at the next start to a stopped one.
	IdleTimeoutMs Opt[int64] `json:"idle_timeout_ms,omitzero"`
	// Create only, never stored or returned: base64 of `USER:PASSWORD` or `USER:TOKEN` for a private image's registry (the `auth` value in ~/.docker/config.json). Makes `image_visibility` `private`, keeping the image to your organization.
	ImageAuth Opt[string] `json:"image_auth,omitzero"`
	// OCI image with an explicit tag (not `latest`) or digest, such as `ubuntu:24.04`, pulled for `linux/amd64`. Defaults to the Sprites base image (Ubuntu with a `sprite` user, sudo, and common tools). Fixed at creation.
	ImageURL Opt[string] `json:"image_url,omitzero"`
	// Whether the image's systemd runs as the Sprite's init. `auto` (the default) runs it when the image's command (Entrypoint and Cmd) is systemd, such as `/sbin/init`, and runs any other command as a process; `systemd` always runs it (the image's command, or `/sbin/init` when the image names none or a shell); `none` always runs the image's command as a process. With systemd as the init, `systemctl` and `journalctl` work, `reboot` restarts systemd in the same Sprite, and `poweroff` stops the Sprite; networking, DNS, and the root mount stay with the platform, so their units are masked. A start that fails because the image has no systemd, or because systemd exits while booting, fails with 422 `system_init_failed`, whose message says why and ends with systemd's last console lines. Can change at any time; takes effect at the next cold start.
	Init SpriteInit `json:"init,omitempty"`
	// vCPUs, 1 to 16. Default 8.
	MaxCPUs Opt[int64] `json:"max_cpus,omitzero"`
	// Root filesystem in GiB, up to 1024 and no smaller than the image. Default 100. An ephemeral disk defaults to 20 and may be at most 100. Fixed at creation.
	MaxDiskGb Opt[float64] `json:"max_disk_gb,omitzero"`
	// Memory in GiB. Fractional values up to 32 are supported. Default 8.
	MaxRAMGb Opt[float64] `json:"max_ram_gb,omitzero"`
}

// Only `name` is required.
type SpriteCreateParams struct {
	// Starts with a letter or digit, then letters, digits, `_`, `.`, or `-`; at most 64 bytes; no `--`; stored lowercase. Becomes the Sprite's hostname.
	Name string `json:"name"`
	// URL access configuration
	URLSettings URLSettingsRequest `json:"url_settings,omitzero"`
	// Labels to assign to the sprite. Each must start with a letter or digit and use only letters, digits, `_`, `.`, `:`, `=`, `/` and `-`, up to 128 bytes. Labels starting with `sprite.` or `sprite:` are reserved.
	Labels Opt[[]string] `json:"labels,omitzero"`
	// False creates the Sprite without starting it. Default true; create then returns once the Sprite is running, which can take minutes for a new image.
	Start           Opt[bool]                `json:"start,omitzero"`
	Config          SpriteConfigParams       `json:"config,omitzero"`
	AccessPolicy    SpriteAccessPolicyParams `json:"access_policy,omitzero"`
	ExternalGroupID Opt[string]              `json:"external_group_id,omitzero"`
	// Named services to define at creation.
	Services Opt[map[string]ServiceDefinitionParams] `json:"services,omitzero"`
}

// The Sprite as stored after the change: the fields of `Sprite`.
type SpriteEvent struct {
	// Name within the organization.
	Name string `json:"name"`
	// Reference to the Sprite, such as `default/my-dev-sprite`.
	Ref string `json:"ref"`
	// Organization slug.
	Organization *string `json:"organization,omitempty"`
	// The runtime's own state, such as `booting` or `warm_stopped`, and `suspended` for a suspended Sprite.
	Status *string `json:"status,omitempty"`
	// Public URL serving the `http` service.
	URL         *string      `json:"url,omitempty"`
	URLSettings *URLSettings `json:"url_settings,omitempty"`
	// Up to 64. Match grants, tokens, and lists.
	Labels       []string            `json:"labels,omitempty"`
	AccessPolicy *SpriteAccessPolicy `json:"access_policy,omitempty"`
	Config       *SpriteConfig       `json:"config,omitempty"`
	// Your own grouping ID.
	ExternalGroupID *string `json:"external_group_id,omitempty"`
	// Named services, keyed by name.
	Services map[string]ServiceDefinition `json:"services,omitempty"`
	// Checkpoint the filesystem was last restored from.
	CurrentCheckpointID *string `json:"current_checkpoint_id,omitempty"`
	// The last runtime failure, if any.
	LastError *string `json:"last_error,omitempty"`
	// Why the Sprite's image failed, or for `system_init_failed` why its init could not start (with systemd's last console lines), while that is its last error.
	LastErrorMessage *string    `json:"last_error_message,omitempty"`
	CreatedAt        *time.Time `json:"created_at,omitempty"`
	UpdatedAt        *time.Time `json:"updated_at,omitempty"`
	// Creation time in Unix milliseconds.
	CreatedAtMs *int64 `json:"created_at_ms,omitempty"`
	// Last update in Unix milliseconds.
	UpdatedAtMs *int64 `json:"updated_at_ms,omitempty"`
}

type SpriteFollowParams struct {
	// End the feed sooner. At most 3600000.
	TimeoutMs Opt[int64] `json:"timeout_ms,omitzero"`
}

func (p SpriteFollowParams) query() url.Values {
	q := url.Values{}
	if v, ok := p.TimeoutMs.Get(); ok {
		q.Set("timeout_ms", strconv.FormatInt(v, 10))
	}
	return q
}

type SpriteForkParams struct {
	// True gives the new Sprite an ephemeral disk: every cold start rebuilds it from this checkpoint, and its writes stay on the host running it. The Sprite itself is not deleted. It counts as a fork, and the checkpoint stays pinned (kept by retention, not deletable) until the new Sprite is deleted. Its disk is the source's size, so the source's `max_disk_gb` must be at most 100. Default false.
	EphemeralDisk Opt[bool] `json:"ephemeral_disk,omitzero"`
	// Checkpoint to fork from.
	ID string `json:"id"`
	// Default `SOURCE-fork-RANDOM`.
	NewSpriteName Opt[string] `json:"new_sprite_name,omitzero"`
}

type SpriteInit string

const (
	SpriteInitAuto    SpriteInit = "auto"
	SpriteInitSystemd SpriteInit = "systemd"
	SpriteInitNone    SpriteInit = "none"
)

// The organization's slug and sprite limits
type SpriteListOrg struct {
	Name         *string `json:"name,omitempty"`
	RunningLimit *int64  `json:"running_limit,omitempty"`
	WarmLimit    *int64  `json:"warm_limit,omitempty"`
	// Number of returned sprites currently running.
	Running *int64 `json:"running,omitempty"`
	// Number of returned sprites currently warm.
	Warm *int64 `json:"warm,omitempty"`
	// Number of returned sprites in any other state.
	Cold *int64 `json:"cold,omitempty"`
}

type SpriteListPagination struct {
	PageSize      int64   `json:"page_size"`
	NextPageToken *string `json:"next_page_token,omitempty"`
}

// List sprites query parameters
type SpriteListParams struct {
	// Filter sprites by name prefix
	Prefix Opt[string] `json:"prefix,omitzero"`
	// Maximum number of results (1-500, default: 50)
	MaxResults Opt[int64] `json:"max_results,omitzero"`
	// Token from previous response for pagination
	ContinuationToken Opt[string] `json:"continuation_token,omitzero"`
}

func (p SpriteListParams) query() url.Values {
	q := url.Values{}
	if v, ok := p.Prefix.Get(); ok {
		q.Set("prefix", v)
	}
	if v, ok := p.MaxResults.Get(); ok {
		q.Set("max_results", strconv.FormatInt(v, 10))
	}
	if v, ok := p.ContinuationToken.Get(); ok {
		q.Set("continuation_token", v)
	}
	return q
}

// List of sprites response
type SpriteListResponse struct {
	// List of sprites
	Sprites []SpriteResponse `json:"sprites"`
	// Whether more results are available
	HasMore bool `json:"has_more"`
	// Token for fetching the next page of results, or null on the last page
	NextContinuationToken *string              `json:"next_continuation_token,omitempty"`
	Pagination            SpriteListPagination `json:"pagination"`
	// Number of returned sprites currently running.
	Running int64 `json:"running"`
	// Number of returned sprites currently warm.
	Warm int64 `json:"warm"`
	// Number of returned sprites currently suspended.
	Suspended int64 `json:"suspended"`
	// Number of returned sprites in any other state.
	Cold int64         `json:"cold"`
	Org  SpriteListOrg `json:"org"`
	// Organization slug.
	Name *string `json:"name,omitempty"`
	// Maximum number of sprites that can run at once.
	RunningLimit *int64 `json:"running_limit,omitempty"`
	// Maximum number of sprites that can be warm at once.
	WarmLimit *int64 `json:"warm_limit,omitempty"`
}

type SpriteLogsParams struct {
	// Keep the stream open for new lines.
	Follow Opt[bool] `json:"follow,omitzero"`
	// End a follow. Default 60000, at most 3600000.
	TimeoutMs Opt[int64] `json:"timeout_ms,omitzero"`
	// Only this service.
	Service Opt[string] `json:"service,omitzero"`
}

func (p SpriteLogsParams) query() url.Values {
	q := url.Values{}
	if v, ok := p.Follow.Get(); ok {
		q.Set("follow", strconv.FormatBool(v))
	}
	if v, ok := p.TimeoutMs.Get(); ok {
		q.Set("timeout_ms", strconv.FormatInt(v, 10))
	}
	if v, ok := p.Service.Get(); ok {
		q.Set("service", v)
	}
	return q
}

// A Sprite. `data` repeats the same object for clients that read it there.
type SpriteResponse struct {
	// Unique sprite identifier
	ID string `json:"id"`
	// Sprite name within the organization.
	Name string `json:"name"`
	// Organization slug
	Organization string `json:"organization"`
	// Sprite HTTP endpoint URL
	URL *string `json:"url,omitempty"`
	// URL access configuration
	URLSettings URLSettings `json:"url_settings"`
	// Runtime status
	Status SpriteRunningStatus `json:"status"`
	// Creation timestamp (ISO 8601)
	CreatedAt time.Time `json:"created_at"`
	// Last update timestamp (ISO 8601)
	UpdatedAt time.Time `json:"updated_at"`
	// Version configured for or currently running on the sprite.
	Version *string `json:"version,omitempty"`
	// Version of the sprite environment image.
	EnvironmentVersion *string `json:"environment_version,omitempty"`
	// When the sprite was last observed running (ISO 8601), null if not tracked
	LastRunningAt *time.Time `json:"last_running_at,omitempty"`
	// When the sprite was last observed warming (ISO 8601), null if not tracked
	LastWarmingAt *time.Time `json:"last_warming_at,omitempty"`
	// Up to 64. Match grants, tokens, and lists.
	Labels []string `json:"labels"`
	// Reference to the Sprite, such as `default/my-dev-sprite`.
	Ref string `json:"ref"`
	// Creation time in Unix milliseconds.
	CreatedAtMs *int64 `json:"created_at_ms,omitempty"`
	// Last update in Unix milliseconds.
	UpdatedAtMs  *int64              `json:"updated_at_ms,omitempty"`
	AccessPolicy *SpriteAccessPolicy `json:"access_policy,omitempty"`
	Config       *SpriteConfig       `json:"config,omitempty"`
	// Your own grouping ID.
	ExternalGroupID *string `json:"external_group_id,omitempty"`
	// Named services, keyed by name. In single-sprite responses, each service with an endpoint also says where it is reached, decided when the request is handled; lists omit these fields.
	Services map[string]Service `json:"services"`
	// Checkpoint the filesystem was last restored from.
	CurrentCheckpointID *string `json:"current_checkpoint_id,omitempty"`
	// The last runtime failure, if any.
	LastError *string `json:"last_error,omitempty"`
	// Why the Sprite's image failed, or for `system_init_failed` why its init could not start (with systemd's last console lines), while that is its last error.
	LastErrorMessage *string `json:"last_error_message,omitempty"`
	// Which Sprites generation runs the Sprite: `sprites_1` or `sprites_2`. Present on `/v1/sprites` list, get, create, and JSON update responses; null only for a backend this API does not name yet.
	Backend    SpriteBackend `json:"backend,omitempty"`
	SpendLimit *SpendLimit   `json:"spend_limit,omitempty"`
	StopReason *StopReason   `json:"stop_reason,omitempty"`
}

type SpriteRestoreParams struct {
	// Checkpoint id.
	ID string `json:"id"`
}

// The Sprite carried on without booting: it woke from warm, or carried on from suspended where it was.
type SpriteResumedEvent struct {
	// The status it started from: `warm_stopped`, `suspended`, or `paused`.
	From *string `json:"from,omitempty"`
	Name *string `json:"name,omitempty"`
	Ref  *string `json:"ref,omitempty"`
	// `running`.
	Status *string `json:"status,omitempty"`
	VM     *VM     `json:"vm,omitempty"`
}

type SpriteRunningStatus string

const (
	SpriteRunningStatusCold      SpriteRunningStatus = "cold"
	SpriteRunningStatusWarm      SpriteRunningStatus = "warm"
	SpriteRunningStatusRunning   SpriteRunningStatus = "running"
	SpriteRunningStatusSuspended SpriteRunningStatus = "suspended"
	SpriteRunningStatusDeleting  SpriteRunningStatus = "deleting"
	SpriteRunningStatusError     SpriteRunningStatus = "error"
)

// All fields are optional.
type SpriteStartParams struct {
	// True boots from the Sprite's files even when it is warm or suspended, discarding what they kept. Fails with `already_running` on a running Sprite.
	Cold Opt[bool] `json:"cold,omitzero"`
}

// Progress of a lifecycle operation: the first line says what was accepted, and later lines each new status (`booting`, `repairing`, `resuming`, `suspending`, `stopping`, `waiting_for_image`). A Sprite is `repairing` while its host repairs its root filesystem before it boots, which can take several minutes; the start waits for it.
type SpriteStatusEvent struct {
	// On the first line: the request accepted, such as `start`, `stop`, or `suspend`.
	Accepted *string `json:"accepted,omitempty"`
	Name     *string `json:"name,omitempty"`
	Ref      *string `json:"ref,omitempty"`
	Status   *string `json:"status,omitempty"`
}

// All fields are optional.
type SpriteStopParams struct {
	// True keeps only the Sprite's files, discarding anything kept in memory, a suspended Sprite's saved memory included.
	Cold Opt[bool] `json:"cold,omitzero"`
	// Skip the graceful guest shutdown.
	Force Opt[bool] `json:"force,omitzero"`
	// `cold` is the same as `cold: true`. `suspend` suspends the Sprite (see Suspend a Sprite). Not with `cold: true`.
	Mode StopRequestMode `json:"mode,omitempty"`
	// How long the guest has to stop and write back its data: 90000 by default for a cold stop, 30000 for a warm one, at most 300000.
	ShutdownTimeoutMs Opt[int64] `json:"shutdown_timeout_ms,omitzero"`
	// Start again after this delay.
	WakeAfterMs Opt[int64] `json:"wake_after_ms,omitzero"`
}

// The Sprite stopped: `status` is `warm_stopped`, `suspended`, or `stopped`.
type SpriteStoppedEvent struct {
	Mode StopRequestMode `json:"mode,omitempty"`
	Name *string         `json:"name,omitempty"`
	// When a suspend could not save the Sprite's memory: `not_running`, `ephemeral_disk`, `network_policy`, `memory_too_large`, or `suspend_failed`.
	Reason *string `json:"reason,omitempty"`
	Ref    *string `json:"ref,omitempty"`
	Status *string `json:"status,omitempty"`
}

// A sprite's state, sent first for each sprite and again whenever its status or version changes, or a heartbeat, sent every 30 seconds without other events
type SpriteStreamEvent struct {
	// The sprite's name, on sprite states
	Name *string `json:"name,omitempty"`
	// The sprite's status, on sprite states
	Status SpriteRunningStatus `json:"status,omitempty"`
	// The sprite's running version, on sprite states
	RunningVersion *string     `json:"running_version,omitempty"`
	LastRunningAt  *time.Time  `json:"last_running_at,omitempty"`
	LastWarmingAt  *time.Time  `json:"last_warming_at,omitempty"`
	StopReason     *StopReason `json:"stop_reason,omitempty"`
	// When the heartbeat was sent, on heartbeats
	Timestamp *time.Time      `json:"timestamp,omitempty"`
	Org       SpriteStreamOrg `json:"org"`
}

// The organization's slug and limits, and how many streamed sprites are in each state
type SpriteStreamOrg struct {
	Name         *string `json:"name,omitempty"`
	RunningLimit *int64  `json:"running_limit,omitempty"`
	WarmLimit    *int64  `json:"warm_limit,omitempty"`
	Running      int64   `json:"running"`
	Warm         int64   `json:"warm"`
	Cold         int64   `json:"cold"`
}

type SpriteStreamParams struct {
	// Filter sprites by name prefix
	Prefix Opt[string] `json:"prefix,omitzero"`
	// How many of the most recently created sprites to send first (1-500, default: 50)
	MaxResults Opt[int64] `json:"max_results,omitzero"`
	// The same as `max_results`
	PageSize Opt[int64] `json:"page_size,omitzero"`
}

func (p SpriteStreamParams) query() url.Values {
	q := url.Values{}
	if v, ok := p.Prefix.Get(); ok {
		q.Set("prefix", v)
	}
	if v, ok := p.MaxResults.Get(); ok {
		q.Set("max_results", strconv.FormatInt(v, 10))
	}
	if v, ok := p.PageSize.Get(); ok {
		q.Set("page_size", strconv.FormatInt(v, 10))
	}
	return q
}

// Update sprite request. Include at least one field. Send `url_settings` in a request of its own: `url_settings` and `labels` answer with JSON, every other field with an NDJSON stream.
type SpriteUpdateParams struct {
	// URL access configuration to update
	URLSettings URLSettingsUpdateRequest `json:"url_settings,omitzero"`
	// Replaces the labels. Restricted tokens cannot change labels. Each must start with a letter or digit and use only letters, digits, `_`, `.`, `:`, `=`, `/` and `-`, up to 128 bytes. Labels starting with `sprite.` or `sprite:` are reserved.
	Labels Opt[[]string] `json:"labels,omitzero"`
	// Labels to add to the current ones. Not with `labels`.
	AddLabels Opt[[]string] `json:"add_labels,omitzero"`
	// Labels to remove from the current ones. Removing a label the Sprite lacks changes nothing. Not with `labels`.
	RemoveLabels Opt[[]string]            `json:"remove_labels,omitzero"`
	AccessPolicy SpriteAccessPolicyParams `json:"access_policy,omitzero"`
	// Changes only the settings it names. CPU, memory, a larger `max_disk_gb`, and `init` apply at the next cold start; `max_disk_gb` cannot shrink, and `image_url` and `ephemeral_disk` cannot change.
	Config          SpriteConfigParams `json:"config,omitzero"`
	ExternalGroupID Opt[string]        `json:"external_group_id,omitzero"`
	// Replaces every service definition.
	Services   Opt[map[string]ServiceDefinitionParams] `json:"services,omitzero"`
	SpendLimit Opt[SpendLimitRequest]                  `json:"spend_limit,omitzero"`
}

// Why the Sprite is stopped, while that holds.
type StopReason struct {
	Reason StopReasonKind `json:"reason,omitempty"`
	At     *time.Time     `json:"at,omitempty"`
}

type StopReasonKind string

const (
	StopReasonKindSpendLimit StopReasonKind = "spend_limit"
)

type StopRequestMode string

const (
	StopRequestModeWarm    StopRequestMode = "warm"
	StopRequestModeCold    StopRequestMode = "cold"
	StopRequestModeSuspend StopRequestMode = "suspend"
)

type TokenAction string

const (
	TokenActionRead        TokenAction = "read"
	TokenActionExec        TokenAction = "exec"
	TokenActionFs          TokenAction = "fs"
	TokenActionConsole     TokenAction = "console"
	TokenActionCheckpoint  TokenAction = "checkpoint"
	TokenActionRestore     TokenAction = "restore"
	TokenActionFork        TokenAction = "fork"
	TokenActionStart       TokenAction = "start"
	TokenActionStop        TokenAction = "stop"
	TokenActionDestroy     TokenAction = "destroy"
	TokenActionServices    TokenAction = "services"
	TokenActionMailbox     TokenAction = "mailbox"
	TokenActionCreate      TokenAction = "create"
	TokenActionUpdate      TokenAction = "update"
	TokenActionOrgRead     TokenAction = "org_read"
	TokenActionOrgAdmin    TokenAction = "org_admin"
	TokenActionAutomations TokenAction = "automations"
	TokenActionProxy       TokenAction = "proxy"
	TokenActionUsage       TokenAction = "usage"
)

// The fields of `CreateTokenRequest` that narrow a child, all optional. Each narrows the copy.
type TokenAttenuateParams struct {
	// Gateway connection id to endpoint patterns; `[]` allows every one.
	Connectors Opt[TokenConnectors] `json:"connectors,omitzero"`
	// Sprites must carry every label. Such a token cannot create Sprites: labeling a new Sprite needs `org_admin`, which a labels limit takes away.
	Labels Opt[[]string] `json:"labels,omitzero"`
	// How many Sprites the token may create, forks included. Every create counts, even one that failed or a Sprite since destroyed. A token with a limit cannot mint children.
	MaxSprites Opt[int64] `json:"max_sprites,omitzero"`
	// The longest `ttl` the token may mint children with. Default 0: none.
	MintTTL Opt[int64] `json:"mint_ttl,omitzero"`
	// Sprite names must start with it.
	NamePrefix Opt[string]          `json:"name_prefix,omitzero"`
	Privileges Opt[TokenPrivileges] `json:"privileges,omitzero"`
	// Sprite URL service name to allowed ports; `[]` allows every port.
	Services Opt[TokenServices] `json:"services,omitzero"`
	// Sprite name, or `*` for every Sprite including new ones, to the actions allowed on it, such as `{"agent-7":["read","exec"]}`. Without it the token is organization-wide like the one it narrows.
	Sprites Opt[TokenSprites] `json:"sprites,omitzero"`
	// An SSH public key line (`ssh-mldsa44-ed25519 AAAA...`) or its `SHA256:...` fingerprint. The token then works only over SSH connections that prove that key, never over HTTP, so it can be carried in an SSH certificate; see the SSH `docs` command.
	SSHKey Opt[string] `json:"ssh_key,omitzero"`
	// Seconds the copy lives, at most a year. Without it, as long as the token.
	TTL Opt[int64] `json:"ttl,omitzero"`
}

type TokenConnectors map[string][]string

// A request with `ttl` mints a child, which the other fields but `description` and `policy` narrow; `sprite` with `ttl` is refused. A request with only `description`, `policy`, `privileges` and `sprite` creates a root instead.
type TokenCreateParams struct {
	// Gateway connection id to endpoint patterns; `[]` allows every one.
	Connectors  Opt[TokenConnectors] `json:"connectors,omitzero"`
	Description Opt[string]          `json:"description,omitzero"`
	// Sprites must carry every label. Such a token cannot create Sprites: labeling a new Sprite needs `org_admin`, which a labels limit takes away.
	Labels Opt[[]string] `json:"labels,omitzero"`
	// How many Sprites the token may create, forks included. Every create counts, even one that failed or a Sprite since destroyed. A token with a limit cannot mint children.
	MaxSprites Opt[int64] `json:"max_sprites,omitzero"`
	// The longest `ttl` the token may mint children with. Default 0: none.
	MintTTL Opt[int64] `json:"mint_ttl,omitzero"`
	// Sprite names must start with it.
	NamePrefix Opt[string] `json:"name_prefix,omitzero"`
	// Restricts a root. A child ignores it.
	Policy     TokenPolicyParams    `json:"policy,omitzero"`
	Privileges Opt[TokenPrivileges] `json:"privileges,omitzero"`
	// Sprite URL service name to allowed ports; `[]` allows every port.
	Services Opt[TokenServices] `json:"services,omitzero"`
	// Limits a root to this one Sprite, by name: every action on it, and nothing on other Sprites or the organization. The token stays bound to that Sprite, not to its name. Needs macaroon tokens.
	Sprite Opt[string] `json:"sprite,omitzero"`
	// Sprite name, or `*` for every Sprite including new ones, to the actions allowed on it, such as `{"agent-7":["read","exec"]}`. Without it the token is organization-wide like the one it narrows.
	Sprites Opt[TokenSprites] `json:"sprites,omitzero"`
	// An SSH public key line (`ssh-mldsa44-ed25519 AAAA...`) or its `SHA256:...` fingerprint. The token then works only over SSH connections that prove that key, never over HTTP, so it can be carried in an SSH certificate; see the SSH `docs` command.
	SSHKey Opt[string] `json:"ssh_key,omitzero"`
	// Seconds the child lives, at most a year. Required with any field that narrows a child.
	TTL Opt[int64] `json:"ttl,omitzero"`
}

// Token metadata. Token values are never listed.
type TokenList struct {
	Tokens []TokenListTokensItem `json:"tokens"`
}

type TokenListTokensItem struct {
	CreatedBy   *string                   `json:"created_by,omitempty"`
	Description *string                   `json:"description,omitempty"`
	Format      TokenListTokensItemFormat `json:"format,omitempty"`
	ID          *string                   `json:"id,omitempty"`
	InsertedAt  *time.Time                `json:"inserted_at,omitempty"`
	LastUsedAt  *time.Time                `json:"last_used_at,omitempty"`
	// Null when no policy is configured.
	Policy     *TokenPolicy    `json:"policy,omitempty"`
	Privileges TokenPrivileges `json:"privileges,omitempty"`
	// Unix milliseconds; null unless revoked.
	RevokedAtMs *int64 `json:"revoked_at_ms,omitempty"`
}

type TokenListTokensItemFormat string

const (
	TokenListTokensItemFormatMacaroon TokenListTokensItemFormat = "macaroon"
	TokenListTokensItemFormatOpaque   TokenListTokensItemFormat = "opaque"
)

// Every field is optional. Usage-only tokens may set only expires_at.
type TokenPolicy struct {
	ExpiresAt *time.Time `json:"expires_at,omitempty"`
	// Limits the token to Sprites with this label, and adds it to Sprites it creates.
	Label *string `json:"label,omitempty"`
	// How many Sprites the token may create.
	MaxSpritesTotal *int64 `json:"max_sprites_total,omitempty"`
	// Limits the token to Sprites whose names start with it.
	NamePrefix *string `json:"name_prefix,omitempty"`
	// The one Sprite a root made with `sprite` reaches. Set from `sprite`.
	SpriteID *string `json:"sprite_id,omitempty"`
	// That Sprite's name when the token was made.
	SpriteName *string `json:"sprite_name,omitempty"`
}

// ToParams converts TokenPolicy to the TokenPolicyParams that sends it back.
func (r TokenPolicy) ToParams() TokenPolicyParams {
	var p TokenPolicyParams
	if r.ExpiresAt != nil {
		p.ExpiresAt = Some(*r.ExpiresAt)
	}
	if r.Label != nil {
		p.Label = Some(*r.Label)
	}
	if r.MaxSpritesTotal != nil {
		p.MaxSpritesTotal = Some(*r.MaxSpritesTotal)
	}
	if r.NamePrefix != nil {
		p.NamePrefix = Some(*r.NamePrefix)
	}
	return p
}

// Every field is optional. Usage-only tokens may set only expires_at.
type TokenPolicyParams struct {
	ExpiresAt Opt[time.Time] `json:"expires_at,omitzero"`
	// Limits the token to Sprites with this label, and adds it to Sprites it creates.
	Label Opt[string] `json:"label,omitzero"`
	// How many Sprites the token may create.
	MaxSpritesTotal Opt[int64] `json:"max_sprites_total,omitzero"`
	// Limits the token to Sprites whose names start with it.
	NamePrefix Opt[string] `json:"name_prefix,omitzero"`
}

// Explicit privileges; request values must be unique. Without sprite.full_access a token gets only what the others name: usage.read reads historical usage, service.proxy reaches Sprites' web services. An empty list reads Sprites and the organization.
type TokenPrivileges []TokenPrivilegesItem

type TokenPrivilegesItem string

const (
	TokenPrivilegesItemSpriteFullAccess TokenPrivilegesItem = "sprite.full_access"
	TokenPrivilegesItemUsageRead        TokenPrivilegesItem = "usage.read"
	TokenPrivilegesItemServiceProxy     TokenPrivilegesItem = "service.proxy"
)

type TokenRevokeChildParams struct {
	// The `fm2_...` token to revoke.
	Token string `json:"token"`
}

type TokenServices map[string][]int64

type TokenSprites map[string][]TokenAction

type URLAuth string

const (
	URLAuthSprite URLAuth = "sprite"
	URLAuthPublic URLAuth = "public"
)

type URLPrivateAccess string

const (
	URLPrivateAccessAdmins       URLPrivateAccess = "admins"
	URLPrivateAccessOrganization URLPrivateAccess = "organization"
)

// Who may open the Sprite's URL.
type URLSettings struct {
	// Auth for the `http` service at the Sprite's URL. `sprite` requires a token.
	Auth URLAuth `json:"auth"`
	// Who may access a sprite-authenticated URL.
	PrivateAccess URLPrivateAccess `json:"private_access,omitempty"`
	// Auth for named HTTP services, keyed by service name.
	Services map[string]ServiceURLSettings `json:"services,omitempty"`
}

// URL settings request. An empty object resets the settings to their defaults.
type URLSettingsRequest struct {
	// Authentication type (default: sprite)
	Auth URLAuth `json:"auth,omitempty"`
	// Who may access a sprite-authenticated URL (default: admins). Send it with `auth` `sprite`; without `auth` the request fails with `invalid_url_settings`.
	PrivateAccess URLPrivateAccess `json:"private_access,omitempty"`
}

// URL settings request
type URLSettingsUpdateRequest struct {
	// Authentication type (default: sprite)
	Auth URLAuth `json:"auth,omitempty"`
	// Who may access a sprite-authenticated URL (default: admins). Send it with `auth` `sprite`; without `auth` the request fails with `invalid_url_settings`.
	PrivateAccess URLPrivateAccess `json:"private_access,omitempty"`
	// Auth for named HTTP services, keyed by service name. Named services alone leave the `http` service's auth as it is.
	Services Opt[map[string]ServiceURLSettingsParams] `json:"services,omitzero"`
}

// Recorded provider usage in one time bucket
type UsageBucket struct {
	// Inclusive bucket start in UTC.
	Start time.Time `json:"start"`
	// Exclusive bucket end in UTC. The final bucket may be shorter.
	End time.Time `json:"end"`
	// Sprite reference, present for single-sprite queries and sprite breakdowns.
	SpriteRef *string `json:"sprite_ref,omitempty"`
	// Latest observation in the bucket, or null if none exists.
	LastRecordedAt *time.Time `json:"last_recorded_at,omitempty"`
	// CPU usage in seconds.
	CPUTimeSec float64 `json:"cpu_time_sec"`
	// Reserved memory usage in byte-seconds: configured GiB converted to bytes while running, or for a Sprite running with dynamic memory the memory its host measures it holding.
	ReservedMemoryByteSec float64 `json:"reserved_memory_byte_sec"`
	// Resident bytes of the Sprite's own FlyFS segments multiplied by observed running seconds.
	HotStorageByteSec float64 `json:"hot_storage_byte_sec"`
	// Estimated retained bytes multiplied by seconds. Each Sprite contributes its own committed FlyFS objects and stored hibernation image. Organization totals sum their Sprites.
	StorageByteSec float64 `json:"storage_byte_sec"`
	// Stored hibernation image byte-seconds for this Sprite or the sum across the organization. FlyFS images already contribute to storage_byte_sec. Null when observations do not cover the entire bucket.
	SuspendStorageByteSec *float64 `json:"suspend_storage_byte_sec,omitempty"`
	// Byte-seconds of the custom images the organization holds: the sum, over the bucket, of each held image's own stored size. An image imported by several organizations counts in full for each. Platform images are free and are never counted. An image keeps counting until its data is deleted, which for a private image can be some time after it is released. Present only on organization totals (no group_by, cluster_id or Sprite), and only while image storage is being measured. An image whose size is not measured yet is left out and sets partial.
	ImageStorageByteSec *float64 `json:"image_storage_byte_sec,omitempty"`
	// Observed outbound S3 attempts attributed to this owner, including errors and retries.
	StorageRequestAttempts float64 `json:"storage_request_attempts"`
	// Metered S3 GET and HEAD requests in the bucket.
	StorageReadRequests float64 `json:"storage_read_requests"`
	// Metered S3 PUT, COPY and LIST requests in the bucket.
	StorageWriteRequests float64 `json:"storage_write_requests"`
	// Metered S3 DELETE and multi-object delete requests. A batch counts once.
	StorageDeleteRequests float64 `json:"storage_delete_requests"`
	// Bytes received by the Sprite over its forwarded IP traffic and platform tunnels, excluding managed storage.
	NetworkIngressBytes float64 `json:"network_ingress_bytes"`
	// Bytes sent by the Sprite over its forwarded IP traffic and platform tunnels, excluding managed storage.
	NetworkEgressBytes float64 `json:"network_egress_bytes"`
	// Request payload bytes sent through the storage gateway, excluding HTTP and checksum framing.
	StorageIngressBytes float64 `json:"storage_ingress_bytes"`
	// Response payload bytes returned by the storage gateway, including ranged reads. Managed storage egress is free.
	StorageEgressBytes float64 `json:"storage_egress_bytes"`
}

// Provider usage period
type UsageGetParams struct {
	// Inclusive start time in ISO8601 format.
	Start time.Time `json:"start"`
	// Exclusive end time in ISO8601 format. Defaults to now.
	End Opt[time.Time] `json:"end,omitzero"`
	// Bucket duration, such as 1h, or auto. Minimum 1s. Omit for a single total.
	Interval Opt[string] `json:"interval,omitzero"`
	// Set to sprite for a per-sprite breakdown. Defaults to organization totals.
	GroupBy Opt[string] `json:"group_by,omitzero"`
}

func (p UsageGetParams) query() url.Values {
	q := url.Values{}
	q.Set("start", p.Start.Format(time.RFC3339Nano))
	if v, ok := p.End.Get(); ok {
		q.Set("end", v.Format(time.RFC3339Nano))
	}
	if v, ok := p.Interval.Get(); ok {
		q.Set("interval", v)
	}
	if v, ok := p.GroupBy.Get(); ok {
		q.Set("group_by", v)
	}
	return q
}

// Usage by model
type UsageModelBreakdown struct {
	// Model identifier as reported by the provider.
	Model string `json:"model"`
	// Spend attributed to the model in USD.
	Usd float64 `json:"usd"`
}

// Usage series point
type UsagePoint struct {
	// Unix timestamp in seconds at the start of the bucket.
	TS int64 `json:"ts"`
	// Spend in the bucket in USD.
	Usd float64 `json:"usd"`
}

// Recorded provider usage in time buckets
type UsageResponse struct {
	// Inclusive start in UTC.
	Start time.Time `json:"start"`
	// Exclusive end in UTC.
	End time.Time `json:"end"`
	// Resolved bucket duration, or null when interval is omitted.
	Interval *string `json:"interval,omitempty"`
	// True when the requested period extends past the last settled UTC minute (five-minute publication delay), a retained-storage estimate is incomplete, a held custom image has no measured size yet, or recording gaps were detected. Totals include the available measurements. The optional suspend storage breakdown reports its own coverage with a null value.
	Partial bool `json:"partial"`
	// Available usage ordered by start time and sprite. Missing records contribute zero to these sums. Check partial before treating them as complete totals.
	Usage []UsageBucket `json:"usage"`
}

// Single sprite usage period
type UsageSpriteParams struct {
	// Inclusive start time in ISO8601 format.
	Start time.Time `json:"start"`
	// Exclusive end time in ISO8601 format. Defaults to now.
	End Opt[time.Time] `json:"end,omitzero"`
	// Bucket duration, such as 1h, or auto. Minimum 1s. Omit for a single total.
	Interval Opt[string] `json:"interval,omitzero"`
}

func (p UsageSpriteParams) query() url.Values {
	q := url.Values{}
	q.Set("start", p.Start.Format(time.RFC3339Nano))
	if v, ok := p.End.Get(); ok {
		q.Set("end", v.Format(time.RFC3339Nano))
	}
	if v, ok := p.Interval.Get(); ok {
		q.Set("interval", v)
	}
	return q
}

// Historical sprite discovery period
type UsageSpritesParams struct {
	// Start time in ISO8601 format.
	Start time.Time `json:"start"`
	// End time in ISO8601 format. Defaults to now.
	End Opt[time.Time] `json:"end,omitzero"`
}

func (p UsageSpritesParams) query() url.Values {
	q := url.Values{}
	q.Set("start", p.Start.Format(time.RFC3339Nano))
	if v, ok := p.End.Get(); ok {
		q.Set("end", v.Format(time.RFC3339Nano))
	}
	return q
}

// Sprites with retained usage observations
type UsageSpritesResponse struct {
	// Requested start in UTC.
	Start time.Time `json:"start"`
	// Requested end in UTC.
	End time.Time `json:"end"`
	// Sorted Sprite references with recorded usage in the period, including deleted sprites.
	SpriteRefs []string `json:"sprite_refs"`
}

// The Sprite's virtual machine.
type VM struct {
	ID *string `json:"id,omitempty"`
	// Its runtime status, such as `running`.
	Status *string `json:"status,omitempty"`
	// When it started, in Unix milliseconds.
	StartedAt *int64     `json:"started_at,omitempty"`
	Machine   *VMMachine `json:"machine,omitempty"`
}

// The Sprite booted from its files.
type VMEvent struct {
	// The status it started from: `warm_stopped`, `suspended`, or `stopped`, or `running` for a start of a running Sprite.
	From *string `json:"from,omitempty"`
	Name *string `json:"name,omitempty"`
	// When a suspended Sprite booted without `cold: true`: why its memory could not be restored (`platform_changed`, `disk_changed`, `memory_unreadable`, or `memory_lost`: the machine that kept its memory failed before saving it to storage).
	Reason *string `json:"reason,omitempty"`
	Ref    *string `json:"ref,omitempty"`
	// `running`.
	Status *string `json:"status,omitempty"`
	VM     *VM     `json:"vm,omitempty"`
}

// The machine's size.
type VMMachine struct {
	VCPUCount  *int64 `json:"vcpu_count,omitempty"`
	MemSizeMiB *int64 `json:"mem_size_mib,omitempty"`
}
