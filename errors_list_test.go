package sprites

import (
	"net/http"
	"strings"
	"testing"
)

// errorFromBody builds an APIError the way a real response would.
func errorFromBody(t *testing.T, status int, body string) *APIError {
	t.Helper()

	resp := &http.Response{StatusCode: status, Header: http.Header{}}

	apiErr := parseAPIError(resp, []byte(body))
	if apiErr == nil {
		t.Fatalf("parseAPIError returned nil for status %d", status)
	}

	return apiErr
}

func TestAPIErrorReadsErrorList(t *testing.T) {
	// Validation failures are reported as a list, and until this was parsed
	// the reason was dropped and callers saw only the status.
	apiErr := errorFromBody(t, http.StatusBadRequest,
		`{"errors":["name must be lowercase alphanumeric"]}`)

	if got, want := apiErr.Error(), "name must be lowercase alphanumeric"; got != want {
		t.Errorf("Error() = %q, want %q", got, want)
	}

	if len(apiErr.Errors) != 1 {
		t.Errorf("Errors = %v, want one entry", apiErr.Errors)
	}
}

func TestAPIErrorJoinsSeveralErrors(t *testing.T) {
	apiErr := errorFromBody(t, http.StatusBadRequest,
		`{"errors":["name is required","invalid region"]}`)

	if got, want := apiErr.Error(), "name is required; invalid region"; got != want {
		t.Errorf("Error() = %q, want %q", got, want)
	}
}

func TestAPIErrorPrefersMessageOverList(t *testing.T) {
	// A body carrying both should read as the singular message; the list is
	// still exposed for a caller that wants every reason.
	apiErr := errorFromBody(t, http.StatusBadRequest,
		`{"message":"the headline","errors":["a detail"]}`)

	if got, want := apiErr.Error(), "the headline"; got != want {
		t.Errorf("Error() = %q, want %q", got, want)
	}
	if len(apiErr.Errors) != 1 || apiErr.Errors[0] != "a detail" {
		t.Errorf("Errors = %v, want [a detail]", apiErr.Errors)
	}
}

func TestAPIErrorKeepsSingularShapes(t *testing.T) {
	// The shapes that already worked must keep working.
	if got := errorFromBody(t, http.StatusBadRequest, `{"error":"name is required"}`).Error(); got != "name is required" {
		t.Errorf("Error() = %q, want %q", got, "name is required")
	}

	if got := errorFromBody(t, http.StatusTooManyRequests,
		`{"error":"sprite_creation_rate_limited","message":"slow down"}`).Error(); got != "slow down" {
		t.Errorf("Error() = %q, want %q", got, "slow down")
	}
}

func TestAPIErrorFallsBackWithoutAnyMessage(t *testing.T) {
	if got, want := errorFromBody(t, http.StatusInternalServerError, `{}`).Error(),
		"API error (status 500)"; got != want {
		t.Errorf("Error() = %q, want %q", got, want)
	}

	// An empty list is not a message either.
	if got, want := errorFromBody(t, http.StatusInternalServerError, `{"errors":[]}`).Error(),
		"API error (status 500)"; got != want {
		t.Errorf("Error() = %q, want %q", got, want)
	}
}

// Ensure Sprite name conflicts preserve the API code separately from retry advice.
func TestCreateNameConflict(t *testing.T) {
	for _, tc := range []struct {
		body, code, message string
		retry               bool
	}{
		{`{"code":"name_being_deleted","error":"Retry after deletion.","retryable":true}`, "name_being_deleted", "Retry after deletion.", true},
		{`{"code":"already_exists","error":"Choose another name."}`, "already_exists", "Choose another name.", false},
		{`{"code":"already_exists","message":"Existing sprite","error":"short"}`, "already_exists", "Existing sprite", false},
		{`{"error":"sprite_creation_rate_limited","message":"Wait."}`, "sprite_creation_rate_limited", "Wait.", false},
	} {
		e := errorFromBody(t, 409, tc.body)
		if e.ErrorCode != tc.code || e.Message != tc.message || e.Error() != tc.message || e.Retryable != tc.retry {
			t.Errorf("%s: %+v", tc.body, *e)
		}
	}
}

// Ensure structured conflicts keep the actionable reason and request ID without exposing the body.
func TestStructuredConflict(t *testing.T) {
	resp := &http.Response{StatusCode: 409, Header: http.Header{"Fly-Request-Id": {"trace"}}}
	e := ParseAPIError(resp, []byte(`{"error":{"code":"idempotency_conflict","message":"Inspect the destination.","details":{"reason":"destination_indexed","other":"hidden"}}}`))
	if e.ErrorCode != "idempotency_conflict" || e.Reason != "destination_indexed" || e.RequestID != "trace" || e.Error() != "Inspect the destination." {
		t.Fatalf("%+v", *e)
	}
}

// Ensure unexpected optional fields do not erase usable codes and reasons.
func TestPartialErrorFields(t *testing.T) {
	e := errorFromBody(t, 400, `{"error":"validation_failed","errors":{"name":["is taken"]}}`)
	if e.ErrorCode != "validation_failed" || !strings.Contains(e.Error(), "is taken") {
		t.Fatalf("%+v", *e)
	}
	e = errorFromBody(t, 404, `{"error":"not_found","message":"Sprite not found","code":404}`)
	if e.ErrorCode != "not_found" || e.Message != "Sprite not found" {
		t.Fatalf("%+v", *e)
	}
	e = errorFromBody(t, 429, `{"error":{"code":"org_limit_exceeded","details":{"reason":"quota","setting":"disk","limit":"8GB"}}}`)
	if e.Reason != "quota" || e.Setting != "disk" || e.Limit != 0 {
		t.Fatalf("%+v", *e)
	}
}

// Ensure nested errors refine the fields they specify without dropping other details.
func TestMixedAPIErrorEnvelopes(t *testing.T) {
	e := errorFromBody(t, 400, `{"error":"invalid","message":"Invalid input","errors":{"name":["is taken"]}}`)
	if e.ErrorCode != "invalid" || !strings.Contains(e.Error(), "is taken") {
		t.Fatalf("%+v", *e)
	}
	e = errorFromBody(t, 409, `{"message":"Try again.","error":{"code":"name_being_deleted"}}`)
	if e.Message != "Try again." || e.ErrorCode != "name_being_deleted" {
		t.Fatalf("%+v", *e)
	}
	e = errorFromBody(t, 429, `{"code":"org_limit_exceeded","limit":4,"current_count":4,"error":{"message":"Check quota.","details":{"reason":"quota"}}}`)
	if e.Message != "Check quota." || e.ErrorCode != "org_limit_exceeded" || e.Limit != 4 || e.CurrentCount != 4 || e.Reason != "quota" {
		t.Fatalf("%+v", *e)
	}
}
