package sprites

import (
	"context"
	"net/http"
	"net/http/httptest"
	"testing"
)

// Ensure a strict delete reports its policy, still fails on absence and leaves other methods alone.
func TestDeletePolicy(t *testing.T) {
	seen := make(chan string, 3)
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		want := ""
		if r.Method == "DELETE" {
			want = "require-existing"
		}
		if got := r.Header.Get("Sprites-Delete-Policy"); got != want {
			t.Errorf("%s: got %q, want %q", r.Method, got, want)
		}
		seen <- r.Method
		w.WriteHeader(http.StatusNotFound)
	}))
	defer srv.Close()
	client := NewClient(WithBaseURL(srv.URL))
	if err := client.Sprites.Delete(context.Background(), "box"); err == nil {
		t.Fatal("missing Sprite should fail")
	}
	_, _ = client.Sprites.Get(context.Background(), "box")
	if len(seen) != 2 || <-seen != "DELETE" || <-seen != "GET" {
		t.Fatal("expected DELETE followed by GET")
	}
}

// Ensure a retry cannot claim that a Sprite was absent before the original attempt.
func TestDeleteRetryPolicy(t *testing.T) {
	headers := make(chan string, 2)
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		headers <- r.Header.Get("Sprites-Delete-Policy")
		if len(headers) == 1 {
			w.WriteHeader(http.StatusBadGateway)
			return
		}
		w.WriteHeader(http.StatusNotFound)
	}))
	defer srv.Close()
	client := NewClient(WithBaseURL(srv.URL), WithMaxRetries(1))
	if err := client.Sprites.Delete(context.Background(), "box"); err == nil || len(headers) != 2 || <-headers != "require-existing" || <-headers != "" {
		t.Fatal("expected the policy only on the initial request")
	}
}
