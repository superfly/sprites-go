package sprites

import (
	"encoding/json"
	"errors"
	"fmt"
	"net/http"
	"strconv"
	"strings"
)

// Error codes returned by the API.
const (
	ErrCodeFileTooLarge            = "file_too_large"
	ErrCodeCreationRateLimited     = "sprite_creation_rate_limited"
	ErrCodeConcurrentLimitExceeded = "concurrent_sprite_limit_exceeded"
)

// APIError represents a structured error response from the Sprites API.
// It implements the error interface and provides detailed information about
// rate limits and other API errors.
type APIError struct {
	// ErrorCode is the machine-readable error code (e.g., "sprite_creation_rate_limited")
	ErrorCode string `json:"error"`

	// Message is the human-readable error message
	Message string `json:"message"`

	// Retryable is the API's explicit retry hint, independent of HTTP status.
	Retryable bool `json:"retryable,omitempty"`

	// Reason and Setting refine a structured error without retaining the full body.
	Reason  string `json:"-"`
	Setting string `json:"-"`

	// Errors holds the messages from endpoints that report validation
	// failures as a list rather than as a single message — a create
	// rejected for several reasons at once returns one entry per reason.
	Errors []string `json:"errors"`

	// MaxBytes is the filesystem write limit in bytes, or zero if unknown.
	MaxBytes int64 `json:"-"`

	// Limit is the rate limit value (e.g., 10 sprites per minute)
	Limit int `json:"limit,omitempty"`

	// WindowSeconds is the rate limit window in seconds
	WindowSeconds int `json:"window_seconds,omitempty"`

	// RetryAfterSeconds is the number of seconds to wait before retrying
	RetryAfterSeconds int `json:"retry_after_seconds,omitempty"`

	// CurrentCount is the current count (for concurrent limit errors)
	CurrentCount int `json:"current_count,omitempty"`

	// UpgradeAvailable indicates if an upgrade is available
	UpgradeAvailable bool `json:"upgrade_available,omitempty"`

	// UpgradeURL is the URL to upgrade the account (for rate limit errors)
	UpgradeURL string `json:"upgrade_url,omitempty"`

	// StatusCode is the HTTP status code (not from JSON, set by parser)
	StatusCode int `json:"-"`

	// RetryAfterHeader is the Retry-After header value in seconds
	RetryAfterHeader int `json:"-"`

	// RateLimitLimit is the X-RateLimit-Limit header value
	RateLimitLimit int `json:"-"`

	// RateLimitRemaining is the X-RateLimit-Remaining header value
	RateLimitRemaining int `json:"-"`

	// RateLimitReset is the X-RateLimit-Reset header value (Unix timestamp)
	RateLimitReset int64 `json:"-"`

	// RequestID is the Fly-Request-Id header, which correlates this call
	// with sprites-api and fly-proxy logs. Set from the response, never
	// from the body.
	RequestID string `json:"-"`
}

// Error implements the error interface
func (e *APIError) Error() string {
	if e.Message != "" {
		return e.Message
	}
	if e.ErrorCode != "" {
		return e.ErrorCode
	}
	// Validation failures arrive only as a list. Without this the reason the
	// server gave is dropped and the caller is left with the bare status.
	if joined := strings.Join(e.Errors, "; "); joined != "" {
		return joined
	}

	return fmt.Sprintf("API error (status %d)", e.StatusCode)
}

// IsRateLimitError returns true if this is a 429 rate limit error
func (e *APIError) IsRateLimitError() bool {
	return e.StatusCode == http.StatusTooManyRequests
}

// IsCreationRateLimited returns true if this is a sprite creation rate limit error
func (e *APIError) IsCreationRateLimited() bool {
	return e.ErrorCode == ErrCodeCreationRateLimited
}

// IsConcurrentLimitExceeded returns true if this is a concurrent sprite limit error
func (e *APIError) IsConcurrentLimitExceeded() bool {
	return e.ErrorCode == ErrCodeConcurrentLimitExceeded || e.IsActiveSpriteLimitExceeded()
}

// IsActiveSpriteLimitExceeded identifies an organization quota on running Sprites.
func (e *APIError) IsActiveSpriteLimitExceeded() bool {
	return e.StatusCode == http.StatusTooManyRequests && e.ErrorCode == "org_limit_exceeded" && e.Setting == "max_active_sprites"
}

// GetRetryAfterSeconds returns the number of seconds to wait before retrying.
// It prefers the JSON field, falling back to the header value.
func (e *APIError) GetRetryAfterSeconds() int {
	if e.RetryAfterSeconds > 0 {
		return e.RetryAfterSeconds
	}

	return e.RetryAfterHeader
}

// parseAPIError attempts to parse a structured API error from an HTTP response.
// Returns nil if the response is not an error (status < 400).
func parseAPIError(resp *http.Response, body []byte) *APIError {
	if resp.StatusCode < 400 {
		return nil
	}

	apiErr := &APIError{
		StatusCode: resp.StatusCode,
	}

	// Correlation first: it is the field that stays useful when everything
	// else about the response is empty.
	apiErr.RequestID = resp.Header.Get("Fly-Request-Id")

	// Parse rate limit headers
	if ra := resp.Header.Get("Retry-After"); ra != "" {
		if v, err := strconv.Atoi(ra); err == nil {
			apiErr.RetryAfterHeader = v
		}
	}
	if rl := resp.Header.Get("X-RateLimit-Limit"); rl != "" {
		if v, err := strconv.Atoi(rl); err == nil {
			apiErr.RateLimitLimit = v
		}
	}
	if rr := resp.Header.Get("X-RateLimit-Remaining"); rr != "" {
		if v, err := strconv.Atoi(rr); err == nil {
			apiErr.RateLimitRemaining = v
		}
	}
	if rs := resp.Header.Get("X-RateLimit-Reset"); rs != "" {
		if v, err := strconv.ParseInt(rs, 10, 64); err == nil {
			apiErr.RateLimitReset = v
		}
	}

	// The original API uses error for a code. Create uses it for human
	// text alongside code, and newer endpoints nest both under error.
	if len(body) > 0 {
		payload := struct {
			*APIError
			Error json.RawMessage `json:"error"`
			Code  json.RawMessage `json:"code"`
		}{APIError: apiErr}
		// A mismatched optional field must not hide a valid error code.
		err := json.Unmarshal(body, &payload)
		_ = json.Unmarshal(payload.Code, &apiErr.ErrorCode)
		if len(payload.Error) > 0 {
			apiErr.parseError(payload.Error, body)
		}
		// Preserve legacy diagnostics when errors is a field map instead of a list.
		if err != nil {
			apiErr.Message = string(body)
		}
	}

	if apiErr.IsActiveSpriteLimitExceeded() {
		apiErr.Message = "Your organization has reached its running Sprite limit."
		if apiErr.Limit > 0 {
			apiErr.Message = fmt.Sprintf("Your organization has reached its limit of %d running Sprites.", apiErr.Limit)
		}
		apiErr.Message += " Stop an unused Sprite or wait for one to stop, then try again."
	}

	// Fallback message if nothing was parsed
	if apiErr.Message == "" && apiErr.ErrorCode == "" && len(apiErr.Errors) == 0 {
		apiErr.Message = fmt.Sprintf("API error (status %d)", resp.StatusCode)
	}

	return apiErr
}

func (e *APIError) parseError(raw json.RawMessage, body []byte) {
	var value string
	if json.Unmarshal(raw, &value) == nil {
		if e.ErrorCode == "" {
			e.ErrorCode = value
		} else if e.Message == "" {
			e.Message = value
		}

		return
	}

	var nested struct {
		Code      string          `json:"code"`
		Message   string          `json:"message"`
		Retryable bool            `json:"retryable"`
		Details   json.RawMessage `json:"details"`
	}
	_ = json.Unmarshal(raw, &nested)
	if nested.Code == "" && nested.Message == "" && e.ErrorCode == "" && e.Message == "" {
		e.Message = string(body)
	}
	if nested.Code != "" {
		e.ErrorCode = nested.Code
	}
	if nested.Message != "" {
		e.Message = nested.Message
	}
	e.Retryable = e.Retryable || nested.Retryable
	var d struct {
		Reason  string `json:"reason"`
		Setting string `json:"setting"`
		Limit   int    `json:"limit"`
		Count   int    `json:"count"`
	}
	if len(nested.Details) > 0 {
		// Keep fields decoded independently of optional, nonnumeric limits.
		d.Limit, d.Count = e.Limit, e.CurrentCount
		_ = json.Unmarshal(nested.Details, &d)
		e.Reason, e.Setting = d.Reason, d.Setting
		e.Limit, e.CurrentCount = d.Limit, d.Count
	}
}

// IsAPIError checks if an error is an APIError and returns it.
// Returns nil if the error is not an APIError.
func IsAPIError(err error) *APIError {
	var apiErr *APIError
	if errors.As(err, &apiErr) {
		return apiErr
	}

	return nil
}

// IsRateLimitError checks if an error is a rate limit error (HTTP 429).
// Returns the APIError if it is, nil otherwise.
func IsRateLimitErr(err error) *APIError {
	if apiErr := IsAPIError(err); apiErr != nil && apiErr.IsRateLimitError() {
		return apiErr
	}

	return nil
}

// ParseAPIError parses an API error from an HTTP response.
// Returns nil if the response is not an error (status < 400).
// This is the exported version of parseAPIError for use by clients.
func ParseAPIError(resp *http.Response, body []byte) *APIError {
	return parseAPIError(resp, body)
}

// StatusError renders a non-2xx response in the form callers have always
// seen, with the Fly request ID appended when the response carried one.
//
// Why the text is preserved rather than replaced by APIError.Error(): that
// method returns only the message, so routing these call sites through it
// would silently drop the "API returned status NNN" prefix that downstream
// tooling matches on. The point here is to ADD correlation, not to change
// what anything already parses.
//
// Why it matters: a non-2xx with an empty body renders as the whole of
//
//	API returned status 502:
//
// and there is nothing in that to find in a log. On one soak run a restore
// failed exactly that way, and a later search turned up a burst of 21
// fly-proxy PU02 502s it almost certainly belonged to -- "almost certainly"
// being where it stopped, because the request ID was sitting in the response
// this function's callers were discarding. See superfly/sprite-harness#92.
//
// Only Fly-Request-Id is added. Copying headers wholesale would eventually
// echo the Authorization header these requests set, into text that callers
// print and archive.
func StatusError(resp *http.Response, body []byte) error {
	msg := fmt.Sprintf("API returned status %d: %s", resp.StatusCode, string(body))
	if id := resp.Header.Get("Fly-Request-Id"); id != "" {
		msg += fmt.Sprintf("\nfly-request-id: %s", id)
	}

	return errors.New(msg)
}

// typedStatusError is StatusError with the parsed APIError underneath, so
// errors.As can find the status and the API's error code while the text stays
// what callers have always seen. It is StatusError itself for a response that
// is not an error.
func typedStatusError(resp *http.Response, body []byte) error {
	err := StatusError(resp, body)

	apiErr := parseAPIError(resp, body)
	if apiErr == nil {
		return err
	}

	return &statusAPIError{msg: err.Error(), apiErr: apiErr}
}

// statusAPIError carries StatusError's text and unwraps to the APIError
// parsed from the same response.
type statusAPIError struct {
	msg    string
	apiErr *APIError
}

// Error returns the StatusError text.
func (e *statusAPIError) Error() string { return e.msg }

// Unwrap returns the parsed APIError.
func (e *statusAPIError) Unwrap() error { return e.apiErr }

// withRequestID adds response correlation to an error while preserving the
// original error for errors.Is/errors.As. Errors without a request ID retain
// their original identity and text.
func withRequestID(err error, requestID string) error {
	if requestID == "" {
		return err
	}

	return fmt.Errorf("%w\nfly-request-id: %s", err, requestID)
}
