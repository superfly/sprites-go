package sprites

import (
	"context"
	"net/http"
	"net/http/httptest"
	"testing"
)

// Ensure a strict delete reports its policy, still fails on absence and leaves other methods alone.
func TestDeletePolicy(t *testing.T) {
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		want := ""
		if r.Method == "DELETE" {
			want = "require-existing"
		}
		if got := r.Header.Get("Sprites-Delete-Policy"); got != want {
			t.Errorf("%s: got %q, want %q", r.Method, got, want)
		}
		w.WriteHeader(http.StatusNotFound)
	}))
	defer srv.Close()
	client := NewClient(WithBaseURL(srv.URL))
	if err := client.Sprites.Delete(context.Background(), "box"); err == nil {
		t.Fatal("missing Sprite should fail")
	}
	_, _ = client.Sprites.Get(context.Background(), "box")
}
