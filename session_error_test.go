package sprites

import (
	"context"
	"errors"
	"net/http"
	"net/http/httptest"
	"testing"
)

// A sprite that does not exist: the error reads as it always has, and the
// API's answer is underneath for callers to recognise.
func TestListSessionsMissingSprite(t *testing.T) {
	const body = `{"error":"sprite not found"}`

	server := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Fly-Request-Id", "01M19T3EMF8NHCPCPR0YN9ZRYW-lax")
		w.WriteHeader(http.StatusNotFound)
		_, _ = w.Write([]byte(body))
	}))
	defer server.Close()

	client := New("test-token", WithBaseURL(server.URL))
	_, err := client.ListSessions(context.Background(), "ghost")
	if err == nil {
		t.Fatal("no error returned")
	}

	want := "API returned status 404: " + body + "\nfly-request-id: 01M19T3EMF8NHCPCPR0YN9ZRYW-lax"
	if err.Error() != want {
		t.Errorf("error = %q, want %q", err, want)
	}

	var apiErr *APIError
	if !errors.As(err, &apiErr) {
		t.Fatalf("error %v does not unwrap to an APIError", err)
	}
	if apiErr.StatusCode != http.StatusNotFound || apiErr.Error() != "sprite not found" {
		t.Errorf("APIError = %d %q, want 404 %q", apiErr.StatusCode, apiErr.Error(), "sprite not found")
	}
	if apiErr.RequestID != "01M19T3EMF8NHCPCPR0YN9ZRYW-lax" {
		t.Errorf("RequestID = %q", apiErr.RequestID)
	}
}
