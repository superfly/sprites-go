package sprites

import (
	"context"
	"net/http"
	"net/http/httptest"
	"testing"
	"time"
)

func TestStopReason(t *testing.T) {
	const stopped = `{"name":"dev","status":"cold","stop_reason":{"reason":"spend_limit","at":"2026-12-08T19:00:00Z"}}`

	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Type", "application/json")
		if r.URL.Path == "/v1/sprites" {
			_, _ = w.Write([]byte(`{"sprites":[` + stopped + `,{"name":"web","status":"running"}]}`))
			return
		}
		_, _ = w.Write([]byte(stopped))
	}))
	t.Cleanup(srv.Close)

	c := New("token", WithBaseURL(srv.URL), WithDisableControl())
	want := StopReason{Reason: "spend_limit", At: time.Date(2026, 12, 8, 19, 0, 0, 0, time.UTC)}

	got, err := c.GetSprite(context.Background(), "dev")
	if err != nil {
		t.Fatal(err)
	}
	if got.StopReason == nil || *got.StopReason != want {
		t.Errorf("GetSprite: StopReason = %+v, want %+v", got.StopReason, want)
	}

	list, err := c.ListAllSpritesResult(context.Background(), "", nil)
	if err != nil {
		t.Fatal(err)
	}
	if len(list.Sprites) != 2 {
		t.Fatalf("listed %d sprites, want 2", len(list.Sprites))
	}
	if s := list.Sprites[0].StopReason; s == nil || *s != want {
		t.Errorf("list: StopReason = %+v, want %+v", s, want)
	}
	if s := list.Sprites[1].StopReason; s != nil {
		t.Errorf("list: a running sprite has StopReason %+v, want nil", s)
	}
}
