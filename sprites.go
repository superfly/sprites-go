package sprites

import (
	"context"
	"io"
	"iter"
	"net/url"
)

type SpritesAPI interface {
	List(ctx context.Context, params SpriteListParams, opts ...Option) (*SpriteListResponse, error)
	ListAll(ctx context.Context, params SpriteListParams, opts ...Option) iter.Seq2[*SpriteResponse, error]
	Stream(ctx context.Context, params SpriteStreamParams, opts ...Option) (*Stream[*SpriteStreamEvent], error)
	Create(ctx context.Context, params SpriteCreateParams, opts ...Option) (*SpriteResponse, error)
	Get(ctx context.Context, name string, opts ...Option) (*SpriteResponse, error)
	Update(ctx context.Context, name string, params SpriteUpdateParams, opts ...Option) (*SpriteResponse, error)
	Delete(ctx context.Context, name string, opts ...Option) error
	Start(ctx context.Context, name string, params SpriteStartParams, opts ...Option) (*Stream[SpriteStartEvent], error)
	Stop(ctx context.Context, name string, params SpriteStopParams, opts ...Option) (*Stream[SpriteStopEvent], error)
	Suspend(ctx context.Context, name string, params SpriteStopParams, opts ...Option) (*Stream[SpriteStopEvent], error)
	Fork(ctx context.Context, name string, params SpriteForkParams, opts ...Option) (*Stream[SpriteForkEvent], error)
	Restore(ctx context.Context, name string, params SpriteRestoreParams, opts ...Option) (*Stream[SpriteRestoreEvent], error)
	Follow(ctx context.Context, name string, params SpriteFollowParams, opts ...Option) (*Stream[SpriteChangefeedEvent], error)
	Logs(ctx context.Context, name string, params SpriteLogsParams, opts ...Option) (*Stream[SpriteLogEvent], error)
}

var _ SpritesAPI = (*SpritesService)(nil)

type SpritesService struct {
	client        *Client
	KeepAwake     *KeepAwakeService
	Checkpoints   *CheckpointsService
	Exec          *ExecService
	Files         *FilesService
	NetworkPolicy *NetworkPolicyService
	Services      *ServicesService
	Automations   *AutomationsService
	ServiceGrants *SpriteServiceGrantsService
}

// List Sprites
//
// Pages through the organization's Sprites. With `Accept: application/x-ndjson` the response starts with the newest `max_results` Sprites and stays open for status changes; prefer `GET /v1/changefeed` for that.
func (s *SpritesService) List(ctx context.Context, params SpriteListParams, opts ...Option) (*SpriteListResponse, error) {
	resp, err := s.client.send(ctx, request{
		method:   "GET",
		path:     "/sprites",
		query:    params.query(),
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[SpriteListResponse](resp)
}

// ListAll iterates over the results of List, fetching each page as it goes.
func (s *SpritesService) ListAll(ctx context.Context, params SpriteListParams, opts ...Option) iter.Seq2[*SpriteResponse, error] {
	return func(yield func(*SpriteResponse, error) bool) {
		for {
			page, err := s.List(ctx, params, opts...)
			if err != nil {
				yield(nil, err)
				return
			}
			for i := range page.Sprites {
				if !yield(&page.Sprites[i], nil) {
					return
				}
			}
			var next string
			if page.NextContinuationToken != nil {
				next = *page.NextContinuationToken
			}
			if next == "" {
				return
			}
			params.ContinuationToken = Some(next)
		}
	}
}

// Stream sprites
//
// Stream the most recently created `max_results` sprites, then their runtime changes, with a heartbeat every 30 seconds, for as long as the connection stays open. Page through every sprite with the JSON list instead.
func (s *SpritesService) Stream(ctx context.Context, params SpriteStreamParams, opts ...Option) (*Stream[*SpriteStreamEvent], error) {
	resp, err := s.client.send(ctx, request{
		method:   "GET",
		path:     "/sprites",
		query:    params.query(),
		accept:   "application/x-ndjson",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return newStream(resp, decodeEvent[SpriteStreamEvent]), nil
}

// Create a Sprite
//
// Returns once the Sprite is running, or created with `start: false`. Pulling a new image can take minutes. Commands run as the image's default user: `sprite` in the base image, root in most others.
//
// An organization's plan sets how fast it can create Sprites and how many can run at once (by default 10 creates a minute and 10 running). Past either limit the create answers 429 with a `Retry-After` header: `rate_limited` for the create rate (`details.setting` is `sprite_creates_per_minute`, `details.retry_ms` says when the window reopens, and `upgrade_url` beside `error`, when a higher plan raises the rate, is where to change the plan), or `org_limit_exceeded` for running Sprites (`details.setting` is `max_active_sprites`, and `upgrade_url` beside `error` is where to change the plan). A Sprites 1 create answers `sprite_creation_rate_limited` or `concurrent_sprite_limit_exceeded` instead.
//
// A name already in use answers 409 with `code` `already_exists`; a name whose Sprite is still being deleted answers 409 `name_being_deleted` with `retryable` true.
func (s *SpritesService) Create(ctx context.Context, params SpriteCreateParams, opts ...Option) (*SpriteResponse, error) {
	resp, err := s.client.send(ctx, request{
		method: "POST",
		path:   "/sprites",
		body:   params,
		errors: []errorType{
			{status: 429, mediaType: "application/json", literals: map[string]any{"error": "sprite_creation_rate_limited"}, value: func() error { return new(CreationRateLimitError) }},
			{status: 429, mediaType: "application/json", literals: map[string]any{"error": "concurrent_sprite_limit_exceeded"}, value: func() error { return new(ConcurrentLimitError) }},
			{status: 402, mediaType: "application/problem+json", literals: map[string]any{}, value: func() error { return new(BillingProblem) }},
			{status: 403, mediaType: "application/problem+json", literals: map[string]any{}, value: func() error { return new(BillingProblem) }},
		},
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[SpriteResponse](resp)
}

// Get a Sprite
//
// A Sprite the token cannot see answers 404 with `code` `not_found`.
func (s *SpritesService) Get(ctx context.Context, name string, opts ...Option) (*SpriteResponse, error) {
	resp, err := s.client.send(ctx, request{
		method:   "GET",
		path:     "/sprites/" + url.PathEscape(name),
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[SpriteResponse](resp)
}

// Update a Sprite
//
// Answers with the updated Sprite. URL settings errors: `public_service_not_http` (400) for a TCP service, `service_not_found` (404), and `invalid_url_settings` (400).
func (s *SpritesService) Update(ctx context.Context, name string, params SpriteUpdateParams, opts ...Option) (*SpriteResponse, error) {
	resp, err := s.client.send(ctx, request{
		method: "PUT",
		path:   "/sprites/" + url.PathEscape(name),
		body:   params,
		errors: []errorType{
			{status: 402, mediaType: "application/problem+json", literals: map[string]any{}, value: func() error { return new(BillingProblem) }},
			{status: 403, mediaType: "application/problem+json", literals: map[string]any{}, value: func() error { return new(BillingProblem) }},
		},
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[SpriteResponse](resp)
}

// Delete a Sprite
//
// Destroys the Sprite and its filesystem.
func (s *SpritesService) Delete(ctx context.Context, name string, opts ...Option) error {
	resp, err := s.client.send(ctx, request{
		method:   "DELETE",
		path:     "/sprites/" + url.PathEscape(name),
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return err
	}
	return discard(resp)
}

// Start a Sprite
//
// Starts the Sprite the fastest way it can: a warm Sprite wakes in about a second, a suspended one carries on where it was in a few seconds (with a new IP), and a stopped one boots from its files in a few seconds. A suspended Sprite whose memory cannot be restored boots from its files, and the result says why. `cold: true` boots from the files even when the Sprite is warm or suspended, discarding what they kept; on a running Sprite it fails with `already_running`. Streams `sprite_status` lines, then `sprite_resumed` (it carried on without booting) or `vm` (it booted).
func (s *SpritesService) Start(ctx context.Context, name string, params SpriteStartParams, opts ...Option) (*Stream[SpriteStartEvent], error) {
	r := request{
		method:   "POST",
		path:     "/sprites/" + url.PathEscape(name) + "/start",
		accept:   "application/x-ndjson",
		security: []string{"bearerAuth"},
	}
	if !isZero(params) {
		r.body = params
	}
	resp, err := s.client.send(ctx, r, opts)
	if err != nil {
		return nil, err
	}
	return newStream(resp, decodeSpriteStartEvent), nil
}

// Stop a Sprite
//
// Warm-stops a running Sprite: its processes stop and it stays loaded, so the next start wakes it in about a second. `cold: true` keeps only its files and discards anything kept in memory, a suspended Sprite's saved memory included. `mode: suspend` suspends it (see Suspend a Sprite). Stopping a suspended Sprite leaves it suspended. Streams `sprite_status` lines, then `sprite_stopped`.
func (s *SpritesService) Stop(ctx context.Context, name string, params SpriteStopParams, opts ...Option) (*Stream[SpriteStopEvent], error) {
	r := request{
		method:   "POST",
		path:     "/sprites/" + url.PathEscape(name) + "/stop",
		accept:   "application/x-ndjson",
		security: []string{"bearerAuth"},
	}
	if !isZero(params) {
		r.body = params
	}
	resp, err := s.client.send(ctx, r, opts)
	if err != nil {
		return nil, err
	}
	return newStream(resp, decodeSpriteStopEvent), nil
}

// Suspend a Sprite
//
// Saves the Sprite's memory and stops it. Its next start carries on where it was, with the same processes and in-memory state: in seconds on the machine it ran on, which keeps its memory, or, once its memory is saved to storage (after a while, or when Fly needs that machine), on any machine, with a new IP. A suspend that cannot save the memory of a running Sprite warm-stops it instead, as a stop does, and `sprite_stopped` has a `reason`: `ephemeral_disk`, `network_policy` (some Sprites with a network policy cannot suspend), `memory_too_large` (a Sprite with more than 16 GiB of memory cannot suspend), or `suspend_failed`, after which the Sprite may be stopped rather than warm. Suspending a warm or stopped Sprite leaves it as it is (`reason: not_running`), and a suspended one stays suspended. Changing a suspended Sprite's CPUs or memory, or giving it a network policy, discards its saved memory. Takes a stop's `wake_after_ms`, `shutdown_timeout_ms`, and `force` (a forced suspend is a cold stop). Streams `sprite_status` lines, then `sprite_stopped`.
func (s *SpritesService) Suspend(ctx context.Context, name string, params SpriteStopParams, opts ...Option) (*Stream[SpriteStopEvent], error) {
	r := request{
		method:   "POST",
		path:     "/sprites/" + url.PathEscape(name) + "/suspend",
		accept:   "application/x-ndjson",
		security: []string{"bearerAuth"},
	}
	if !isZero(params) {
		r.body = params
	}
	resp, err := s.client.send(ctx, r, opts)
	if err != nil {
		return nil, err
	}
	return newStream(resp, decodeSpriteStopEvent), nil
}

// Fork a Sprite from a checkpoint
//
// Creates a new Sprite with its own copy of the checkpoint's filesystem and services, and the source Sprite's current config, labels, and network policy (egress rules) as they are at fork time. Changing the source's network policy later does not change existing forks. A checkpoint can have 10,000 live forks, or 100 when its Sprite is itself a fork; deleted forks free their slot. Fork chains go 8 deep. The limit is 30 forks per minute per Sprite. A Sprite with an ephemeral disk answers 409 `ephemeral_disk`. With `ephemeral_disk: true` the new Sprite gets an ephemeral disk, rebuilt from the checkpoint at every cold start. The checkpoint stays pinned until that Sprite is deleted, and its disk is the source's size, at most 100 GiB.
func (s *SpritesService) Fork(ctx context.Context, name string, params SpriteForkParams, opts ...Option) (*Stream[SpriteForkEvent], error) {
	resp, err := s.client.send(ctx, request{
		method:   "POST",
		path:     "/sprites/" + url.PathEscape(name) + "/fork",
		body:     params,
		accept:   "application/x-ndjson",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return newStream(resp, decodeSpriteForkEvent), nil
}

// Restore a checkpoint
//
// Replaces the Sprite's filesystem and services with the checkpoint's and restarts it. Everything since the checkpoint is lost. Limited to 30 a minute per Sprite. A Sprite with an ephemeral disk answers 409 `ephemeral_disk`.
func (s *SpritesService) Restore(ctx context.Context, name string, params SpriteRestoreParams, opts ...Option) (*Stream[SpriteRestoreEvent], error) {
	resp, err := s.client.send(ctx, request{
		method:   "POST",
		path:     "/sprites/" + url.PathEscape(name) + "/restore",
		body:     params,
		accept:   "application/x-ndjson",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return newStream(resp, decodeSpriteRestoreEvent), nil
}

// Follow changes to a Sprite
//
// Like `GET /v1/changefeed` for one Sprite, and also sends its `automations` right after opening and whenever they change, when the token allows `automations` on the Sprite. Needs a full-access token.
func (s *SpritesService) Follow(ctx context.Context, name string, params SpriteFollowParams, opts ...Option) (*Stream[SpriteChangefeedEvent], error) {
	resp, err := s.client.send(ctx, request{
		method:   "GET",
		path:     "/sprites/" + url.PathEscape(name) + "/changefeed",
		query:    params.query(),
		accept:   "application/x-ndjson",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return newStream(resp, decodeSpriteChangefeedEvent), nil
}

// Read a Sprite's logs
//
// Sprite and service output, then a `logs_status` event.
func (s *SpritesService) Logs(ctx context.Context, name string, params SpriteLogsParams, opts ...Option) (*Stream[SpriteLogEvent], error) {
	resp, err := s.client.send(ctx, request{
		method:   "GET",
		path:     "/sprites/" + url.PathEscape(name) + "/logs",
		query:    params.query(),
		accept:   "application/x-ndjson",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return newStream(resp, decodeSpriteLogEvent), nil
}

type KeepAwakeAPI interface {
	Get(ctx context.Context, name string, opts ...Option) (*KeepAwakeLease, error)
	Acquire(ctx context.Context, name string, params KeepAwakeAcquireParams, opts ...Option) (*KeepAwakeLease, error)
	Release(ctx context.Context, name string, opts ...Option) (*KeepAwakeLease, error)
}

var _ KeepAwakeAPI = (*KeepAwakeService)(nil)

type KeepAwakeService struct {
	client *Client
}

// Read a Sprite's keep-awake lease
func (s *KeepAwakeService) Get(ctx context.Context, name string, opts ...Option) (*KeepAwakeLease, error) {
	resp, err := s.client.send(ctx, request{
		method:   "GET",
		path:     "/sprites/" + url.PathEscape(name) + "/keep-awake",
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[KeepAwakeLease](resp)
}

// Keep a Sprite awake
//
// Holds the Sprite awake for up to an hour from now, through work no exec, shell, or connection covers, and starts it if it is stopped. Replaces any earlier lease; renew before it ends. An explicit stop ends it. Needs a full-access token.
func (s *KeepAwakeService) Acquire(ctx context.Context, name string, params KeepAwakeAcquireParams, opts ...Option) (*KeepAwakeLease, error) {
	resp, err := s.client.send(ctx, request{
		method:   "POST",
		path:     "/sprites/" + url.PathEscape(name) + "/keep-awake",
		body:     params,
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[KeepAwakeLease](resp)
}

// Release a keep-awake lease
//
// Ends the lease. The Sprite then idles as usual. Needs a full-access token.
func (s *KeepAwakeService) Release(ctx context.Context, name string, opts ...Option) (*KeepAwakeLease, error) {
	resp, err := s.client.send(ctx, request{
		method:   "DELETE",
		path:     "/sprites/" + url.PathEscape(name) + "/keep-awake",
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[KeepAwakeLease](resp)
}

type CheckpointsAPI interface {
	List(ctx context.Context, name string, opts ...Option) (CheckpointList, error)
	Create(ctx context.Context, name string, params CheckpointCreateParams, opts ...Option) (*Stream[SpriteCheckpointEvent], error)
	Get(ctx context.Context, name string, checkpointID string, opts ...Option) (*Checkpoint, error)
	Delete(ctx context.Context, name string, checkpointID string, opts ...Option) error
	Restore(ctx context.Context, name string, checkpointID string, opts ...Option) (*Stream[SpriteCheckpointEvent], error)
}

var _ CheckpointsAPI = (*CheckpointsService)(nil)

type CheckpointsService struct {
	client *Client
}

// List checkpoints
//
// A Sprite with an ephemeral disk has none.
func (s *CheckpointsService) List(ctx context.Context, name string, opts ...Option) (CheckpointList, error) {
	resp, err := s.client.send(ctx, request{
		method:   "GET",
		path:     "/sprites/" + url.PathEscape(name) + "/checkpoints",
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	value, err := decodeJSON[CheckpointList](resp)
	if err != nil {
		return nil, err
	}
	return *value, nil
}

// Create a checkpoint
//
// Captures the filesystem and services, not memory. Fast: create one before risky work. Limited to 30 a minute per Sprite. A Sprite with an ephemeral disk answers 409 `ephemeral_disk`. When the Sprite's host has too many uploads queued, it answers 503 `storage_busy`; retry shortly.
func (s *CheckpointsService) Create(ctx context.Context, name string, params CheckpointCreateParams, opts ...Option) (*Stream[SpriteCheckpointEvent], error) {
	r := request{
		method:   "POST",
		path:     "/sprites/" + url.PathEscape(name) + "/checkpoint",
		accept:   "application/x-ndjson",
		security: []string{"bearerAuth"},
	}
	if !isZero(params) {
		r.body = params
	}
	resp, err := s.client.send(ctx, r, opts)
	if err != nil {
		return nil, err
	}
	return newStream(resp, decodeSpriteCheckpointEvent), nil
}

// Get a checkpoint
func (s *CheckpointsService) Get(ctx context.Context, name string, checkpointID string, opts ...Option) (*Checkpoint, error) {
	resp, err := s.client.send(ctx, request{
		method:   "GET",
		path:     "/sprites/" + url.PathEscape(name) + "/checkpoints/" + url.PathEscape(checkpointID),
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[Checkpoint](resp)
}

// Delete a checkpoint
//
// Sprites with an ephemeral disk forked from the checkpoint keep starting from it: its data stays until they are deleted. The delete runs on the Sprite's runtime: a cold-stopped Sprite answers `vm_not_running`; start it first.
func (s *CheckpointsService) Delete(ctx context.Context, name string, checkpointID string, opts ...Option) error {
	resp, err := s.client.send(ctx, request{
		method:   "DELETE",
		path:     "/sprites/" + url.PathEscape(name) + "/checkpoints/" + url.PathEscape(checkpointID),
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return err
	}
	return discard(resp)
}

// Restore a checkpoint by ID
//
// Like `POST /restore`, reporting progress as `info` and `complete` lines.
func (s *CheckpointsService) Restore(ctx context.Context, name string, checkpointID string, opts ...Option) (*Stream[SpriteCheckpointEvent], error) {
	resp, err := s.client.send(ctx, request{
		method:   "POST",
		path:     "/sprites/" + url.PathEscape(name) + "/checkpoints/" + url.PathEscape(checkpointID) + "/restore",
		accept:   "application/x-ndjson",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return newStream(resp, decodeSpriteCheckpointEvent), nil
}

type ExecSessionAPI interface {
	List(ctx context.Context, name string, opts ...Option) (*ExecSessionList, error)
	Kill(ctx context.Context, name string, sessionID string, params ExecKillParams, opts ...Option) (*ExecKillResponse, error)
}

var _ ExecSessionAPI = (*ExecService)(nil)

type ExecService struct {
	client *Client
}

// Run a command
//
// Streams `exec_status`, `stdout` and `stderr` events, then a final `exec` event with `exit_status`. Output is sent as text: each sequence of bytes that isn't valid UTF-8 is replaced with U+FFFD and the event is marked `lossy`. For the exact bytes, set `output_encoding` to `base64`: `data`, `stdout` and `stderr` are then base64 and each event says `"encoding": "base64"`. Decode each event's `data` on its own. Exec starts a stopped Sprite.
//
// The JSON body takes `argv` (up to 128 arguments) or `command` (one string run as `/bin/sh -lc COMMAND`), and optionally `dir`, `env` (`{"KEY": "value"}`, up to 64), `user`, `timeout_ms`, `max_output_bytes`, `output_encoding` and `stream` (`false` leaves out the `stdout` and `stderr` events).
//
// A command is killed after 30 seconds unless `timeout_ms` sets a longer limit, up to 600000 (10 minutes); a larger value is refused with `timeout_ms_too_large`. A killed command's stream ends with an `exec_timeout` error.
func (s *ExecService) run(ctx context.Context, name string, params ExecRunParams, opts ...Option) (*Stream[SpriteExecEvent], error) {
	resp, err := s.client.send(ctx, request{
		method:   "POST",
		path:     "/sprites/" + url.PathEscape(name) + "/exec",
		body:     params,
		accept:   "application/x-ndjson",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return newStream(resp, decodeSpriteExecEvent), nil
}

// List exec sessions
//
// Lists the open sessions, including commands still running from `POST /exec`. Each holds one of the Sprite's concurrent exec slots, and `POST /exec/{session_id}/kill` signals any of them.
func (s *ExecService) List(ctx context.Context, name string, opts ...Option) (*ExecSessionList, error) {
	resp, err := s.client.send(ctx, request{
		method:   "GET",
		path:     "/sprites/" + url.PathEscape(name) + "/exec",
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[ExecSessionList](resp)
}

// Signal an exec session
func (s *ExecService) Kill(ctx context.Context, name string, sessionID string, params ExecKillParams, opts ...Option) (*ExecKillResponse, error) {
	r := request{
		method:   "POST",
		path:     "/sprites/" + url.PathEscape(name) + "/exec/" + url.PathEscape(sessionID) + "/kill",
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}
	if !isZero(params) {
		r.body = params
	}
	resp, err := s.client.send(ctx, r, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[ExecKillResponse](resp)
}

type FilesAPI interface {
	Write(ctx context.Context, name string, params FileWriteParams, body io.Reader, opts ...Option) (*FsWriteResponse, error)
}

var _ FilesAPI = (*FilesService)(nil)

type FilesService struct {
	client *Client
}

// Write a file
//
// The body is the file's bytes. Send `Content-Type: application/octet-stream`; another type may be parsed as a form and the file written empty. Starts a stopped Sprite. If the provider connection closes before the result arrives, answers 503 `control_plane_unavailable`. The write may have partially or fully completed; verify the file's state before retrying. Answers 429 `concurrency_limited` with a `Retry-After` header when the Sprite has too many writes in progress at once (about 16); the file is unchanged, so send it again.
func (s *FilesService) Write(ctx context.Context, name string, params FileWriteParams, body io.Reader, opts ...Option) (*FsWriteResponse, error) {
	resp, err := s.client.send(ctx, request{
		method:      "PUT",
		path:        "/sprites/" + url.PathEscape(name) + "/fs/write",
		query:       params.query(),
		body:        body,
		contentType: "application/octet-stream",
		accept:      "application/json",
		security:    []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[FsWriteResponse](resp)
}

type NetworkPolicyAPI interface {
	Get(ctx context.Context, name string, opts ...Option) (*NetworkPolicy, error)
	Set(ctx context.Context, name string, params NetworkPolicySetParams, opts ...Option) (*NetworkPolicy, error)
	Delete(ctx context.Context, name string, opts ...Option) error
	Audit(ctx context.Context, name string, params NetworkPolicyAuditParams, opts ...Option) (*Stream[SpriteEgressAuditEvent], error)
}

var _ NetworkPolicyAPI = (*NetworkPolicyService)(nil)

type NetworkPolicyService struct {
	client *Client
}

// Get the network policy
//
// Reads the policy without waking the Sprite.
func (s *NetworkPolicyService) Get(ctx context.Context, name string, opts ...Option) (*NetworkPolicy, error) {
	resp, err := s.client.send(ctx, request{
		method:   "GET",
		path:     "/sprites/" + url.PathEscape(name) + "/policy/network",
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[NetworkPolicy](resp)
}

// Replace the network policy
//
// Adding the first rules or removing all of them cold-restarts the Sprite; changing one set for another applies in place. A policy that is refused answers 400 with a code in `error`, such as `invalid_policy_address` or `unknown_policy_key`. When the problem is in one rule, `rule` is that rule's zero-based index in `rules`, and `unknown_policy_key` names the field in `key`: `{"error":"unknown_policy_key","rule":3,"key":"ports"}`. A body that is not a JSON object is `invalid_policy_network`.
func (s *NetworkPolicyService) Set(ctx context.Context, name string, params NetworkPolicySetParams, opts ...Option) (*NetworkPolicy, error) {
	resp, err := s.client.send(ctx, request{
		method:   "POST",
		path:     "/sprites/" + url.PathEscape(name) + "/policy/network",
		body:     params,
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[NetworkPolicy](resp)
}

// Remove the network policy
//
// Returns the Sprite to unrestricted egress. Adding the first rules or removing all of them cold-restarts the Sprite; changing one set for another applies in place.
func (s *NetworkPolicyService) Delete(ctx context.Context, name string, opts ...Option) error {
	resp, err := s.client.send(ctx, request{
		method:   "DELETE",
		path:     "/sprites/" + url.PathEscape(name) + "/policy/network",
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return err
	}
	return discard(resp)
}

// Export the egress audit
//
// Strict-egress audit records received from `since_ms` to `until_ms`, inclusive, in time order. Records are stored within about a minute.
func (s *NetworkPolicyService) Audit(ctx context.Context, name string, params NetworkPolicyAuditParams, opts ...Option) (*Stream[SpriteEgressAuditEvent], error) {
	resp, err := s.client.send(ctx, request{
		method:   "GET",
		path:     "/sprites/" + url.PathEscape(name) + "/policy/network/audit",
		query:    params.query(),
		accept:   "application/x-ndjson",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return newStream(resp, decodeSpriteEgressAuditEvent), nil
}

type ServicesAPI interface {
	List(ctx context.Context, name string, opts ...Option) (*ServiceMapResponse, error)
	Replace(ctx context.Context, name string, params ServiceReplaceParams, opts ...Option) (*Stream[SpriteServicesEvent], error)
	Get(ctx context.Context, name string, serviceName string, opts ...Option) (*ServiceResponse, error)
	Set(ctx context.Context, name string, serviceName string, params ServiceDefinitionParams, opts ...Option) (*Stream[SpriteServicesEvent], error)
	Delete(ctx context.Context, name string, serviceName string, opts ...Option) error
	Logs(ctx context.Context, name string, serviceName string, params ServiceLogsParams, opts ...Option) (*Stream[SpriteLogEvent], error)
	Restart(ctx context.Context, name string, serviceName string, opts ...Option) (*Stream[SpriteServiceControlEvent], error)
	Start(ctx context.Context, name string, serviceName string, opts ...Option) (*Stream[SpriteServiceControlEvent], error)
	Stop(ctx context.Context, name string, serviceName string, opts ...Option) (*Stream[SpriteServiceControlEvent], error)
}

var _ ServicesAPI = (*ServicesService)(nil)

type ServicesService struct {
	client *Client
}

// List services
func (s *ServicesService) List(ctx context.Context, name string, opts ...Option) (*ServiceMapResponse, error) {
	resp, err := s.client.send(ctx, request{
		method:   "GET",
		path:     "/sprites/" + url.PathEscape(name) + "/services",
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[ServiceMapResponse](resp)
}

// Replace every service
func (s *ServicesService) Replace(ctx context.Context, name string, params ServiceReplaceParams, opts ...Option) (*Stream[SpriteServicesEvent], error) {
	resp, err := s.client.send(ctx, request{
		method:   "PUT",
		path:     "/sprites/" + url.PathEscape(name) + "/services",
		body:     params,
		accept:   "application/x-ndjson",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return newStream(resp, decodeSpriteServicesEvent), nil
}

// Get a service
//
// Includes `runtime`, the service's current state.
func (s *ServicesService) Get(ctx context.Context, name string, serviceName string, opts ...Option) (*ServiceResponse, error) {
	resp, err := s.client.send(ctx, request{
		method:   "GET",
		path:     "/sprites/" + url.PathEscape(name) + "/services/" + url.PathEscape(serviceName),
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[ServiceResponse](resp)
}

// Create or replace a service
//
// Replaces one named definition and keeps the others. Register descriptive services so other agents can find and use them through discovery.
func (s *ServicesService) Set(ctx context.Context, name string, serviceName string, params ServiceDefinitionParams, opts ...Option) (*Stream[SpriteServicesEvent], error) {
	resp, err := s.client.send(ctx, request{
		method:   "PUT",
		path:     "/sprites/" + url.PathEscape(name) + "/services/" + url.PathEscape(serviceName),
		body:     params,
		accept:   "application/x-ndjson",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return newStream(resp, decodeSpriteServicesEvent), nil
}

// Delete a service
//
// The default `http` service routes the Sprite URL and cannot be deleted: deleting it is refused with 409 `default_service_required`. Change it with a PUT instead.
func (s *ServicesService) Delete(ctx context.Context, name string, serviceName string, opts ...Option) error {
	resp, err := s.client.send(ctx, request{
		method:   "DELETE",
		path:     "/sprites/" + url.PathEscape(name) + "/services/" + url.PathEscape(serviceName),
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return err
	}
	return discard(resp)
}

// Read a service's logs
func (s *ServicesService) Logs(ctx context.Context, name string, serviceName string, params ServiceLogsParams, opts ...Option) (*Stream[SpriteLogEvent], error) {
	resp, err := s.client.send(ctx, request{
		method:   "GET",
		path:     "/sprites/" + url.PathEscape(name) + "/services/" + url.PathEscape(serviceName) + "/logs",
		query:    params.query(),
		accept:   "application/x-ndjson",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return newStream(resp, decodeSpriteLogEvent), nil
}

// Restart a service
//
// Needs the Sprite running.
func (s *ServicesService) Restart(ctx context.Context, name string, serviceName string, opts ...Option) (*Stream[SpriteServiceControlEvent], error) {
	resp, err := s.client.send(ctx, request{
		method:   "POST",
		path:     "/sprites/" + url.PathEscape(name) + "/services/" + url.PathEscape(serviceName) + "/restart",
		accept:   "application/x-ndjson",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return newStream(resp, decodeSpriteServiceControlEvent), nil
}

// Start a service
//
// Needs the Sprite running.
func (s *ServicesService) Start(ctx context.Context, name string, serviceName string, opts ...Option) (*Stream[SpriteServiceControlEvent], error) {
	resp, err := s.client.send(ctx, request{
		method:   "POST",
		path:     "/sprites/" + url.PathEscape(name) + "/services/" + url.PathEscape(serviceName) + "/start",
		accept:   "application/x-ndjson",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return newStream(resp, decodeSpriteServiceControlEvent), nil
}

// Stop a service
//
// Needs the Sprite running.
func (s *ServicesService) Stop(ctx context.Context, name string, serviceName string, opts ...Option) (*Stream[SpriteServiceControlEvent], error) {
	resp, err := s.client.send(ctx, request{
		method:   "POST",
		path:     "/sprites/" + url.PathEscape(name) + "/services/" + url.PathEscape(serviceName) + "/stop",
		accept:   "application/x-ndjson",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return newStream(resp, decodeSpriteServiceControlEvent), nil
}

type AutomationsAPI interface {
	List(ctx context.Context, name string, opts ...Option) (*AutomationListResponse, error)
	Get(ctx context.Context, name string, automationName string, opts ...Option) (*AutomationResponse, error)
	Set(ctx context.Context, name string, automationName string, params AutomationParams, opts ...Option) (*AutomationResponse, error)
	Update(ctx context.Context, name string, automationName string, params AutomationParams, opts ...Option) (*AutomationResponse, error)
	Delete(ctx context.Context, name string, automationName string, opts ...Option) error
	Run(ctx context.Context, name string, automationName string, opts ...Option) (*AutomationResponse, error)
}

var _ AutomationsAPI = (*AutomationsService)(nil)

type AutomationsService struct {
	client *Client
}

// List automations
//
// An exec automation's `argv` is returned whole, so reading automations needs the same token as managing them.
func (s *AutomationsService) List(ctx context.Context, name string, opts ...Option) (*AutomationListResponse, error) {
	resp, err := s.client.send(ctx, request{
		method:   "GET",
		path:     "/sprites/" + url.PathEscape(name) + "/automations",
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[AutomationListResponse](resp)
}

// Get an automation
//
// Includes the next five due times and the last run's outcome. An exec automation's `argv` is returned whole, so reading automations needs the same token as managing them.
func (s *AutomationsService) Get(ctx context.Context, name string, automationName string, opts ...Option) (*AutomationResponse, error) {
	resp, err := s.client.send(ctx, request{
		method:   "GET",
		path:     "/sprites/" + url.PathEscape(name) + "/automations/" + url.PathEscape(automationName),
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[AutomationResponse](resp)
}

// Create or update an automation
//
// Saves a named automation; omitted top-level fields keep their values, and a supplied `when` or `action` replaces the whole object. New automations default to wake and enabled. Up to 10 per Sprite.
func (s *AutomationsService) Set(ctx context.Context, name string, automationName string, params AutomationParams, opts ...Option) (*AutomationResponse, error) {
	resp, err := s.client.send(ctx, request{
		method:   "PUT",
		path:     "/sprites/" + url.PathEscape(name) + "/automations/" + url.PathEscape(automationName),
		body:     params,
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[AutomationResponse](resp)
}

// Update an automation
//
// Saves a named automation; omitted top-level fields keep their values, and a supplied `when` or `action` replaces the whole object. New automations default to wake and enabled. Up to 10 per Sprite.
func (s *AutomationsService) Update(ctx context.Context, name string, automationName string, params AutomationParams, opts ...Option) (*AutomationResponse, error) {
	resp, err := s.client.send(ctx, request{
		method:   "PATCH",
		path:     "/sprites/" + url.PathEscape(name) + "/automations/" + url.PathEscape(automationName),
		body:     params,
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[AutomationResponse](resp)
}

// Delete an automation
func (s *AutomationsService) Delete(ctx context.Context, name string, automationName string, opts ...Option) error {
	resp, err := s.client.send(ctx, request{
		method:   "DELETE",
		path:     "/sprites/" + url.PathEscape(name) + "/automations/" + url.PathEscape(automationName),
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return err
	}
	return discard(resp)
}

// Run an automation now
//
// Runs it immediately, even while paused, without moving its schedule. Acceptance does not mean completion: read the automation for the result.
func (s *AutomationsService) Run(ctx context.Context, name string, automationName string, opts ...Option) (*AutomationResponse, error) {
	resp, err := s.client.send(ctx, request{
		method:   "POST",
		path:     "/sprites/" + url.PathEscape(name) + "/automations/" + url.PathEscape(automationName) + "/run",
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[AutomationResponse](resp)
}

type SpriteServiceGrantsAPI interface {
	List(ctx context.Context, name string, opts ...Option) (*ServiceGrantList, error)
}

var _ SpriteServiceGrantsAPI = (*SpriteServiceGrantsService)(nil)

type SpriteServiceGrantsService struct {
	client *Client
}

// List grants naming a Sprite
func (s *SpriteServiceGrantsService) List(ctx context.Context, name string, opts ...Option) (*ServiceGrantList, error) {
	resp, err := s.client.send(ctx, request{
		method:   "GET",
		path:     "/sprites/" + url.PathEscape(name) + "/service-grants",
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[ServiceGrantList](resp)
}
