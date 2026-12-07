package sprites

import (
	"context"
	"io"
	"net/http"
	"net/http/httptest"
	"strings"
	"testing"
	"time"
)

// automationJSON is a stored automation in the shape the API returns it.
const automationJSON = `{
	"id": "auto_01",
	"name": "nightly",
	"when": {"type": "cron", "expression": "0 3 * * *", "timezone": "America/New_York"},
	"action": {"type": "exec", "argv": ["make", "backup"], "after": "sleep_if_woken", "timeout": 600},
	"enabled": true,
	"next_run_at": "2026-12-05T08:00:00Z",
	"next_runs": ["2026-12-05T08:00:00Z", "2026-12-06T08:00:00Z"],
	"last_scheduled_at": null,
	"last_triggered_at": "2026-12-04T08:00:00Z",
	"last_skipped_at": null,
	"last_skip_reason": null,
	"last_finished_at": "2026-12-04T08:00:05Z",
	"last_exit_code": 0,
	"last_error": null,
	"created_at": "2026-12-01T12:00:00Z",
	"updated_at": "2026-12-02T12:00:00Z"
}`

// recordedRequest is what the fake automations server saw.
type recordedRequest struct {
	method string
	path   string
	auth   string
	body   string
}

// fakeAutomationServer replies to every request with status and body and
// records the request it received.
func fakeAutomationServer(t *testing.T, status int, body string) (*Client, *recordedRequest) {
	t.Helper()
	seen := &recordedRequest{}
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		reqBody, _ := io.ReadAll(r.Body)
		*seen = recordedRequest{method: r.Method, path: r.URL.EscapedPath(), auth: r.Header.Get("Authorization"), body: string(reqBody)}
		w.Header().Set("Fly-Request-Id", "req-123")
		w.WriteHeader(status)
		_, _ = w.Write([]byte(body))
	}))
	t.Cleanup(srv.Close)

	return New("tok", WithBaseURL(srv.URL)), seen
}

func TestListAutomations(t *testing.T) {
	client, seen := fakeAutomationServer(t, http.StatusOK, `{"data": [`+automationJSON+`]}`)

	automations, err := client.Sprite("my-sprite").ListAutomations(context.Background())
	if err != nil {
		t.Fatalf("ListAutomations: %v", err)
	}
	if seen.method != http.MethodGet || seen.path != "/v1/sprites/my-sprite/automations" {
		t.Fatalf("request = %s %s", seen.method, seen.path)
	}
	if seen.auth != "Bearer tok" {
		t.Fatalf("Authorization = %q", seen.auth)
	}
	if len(automations) != 1 {
		t.Fatalf("got %d automations, want 1", len(automations))
	}

	a := automations[0]
	if a.Name != "nightly" || a.ID != "auto_01" || !a.Enabled {
		t.Errorf("automation = %+v", a)
	}
	if a.When != (AutomationTrigger{Type: "cron", Expression: "0 3 * * *", Timezone: "America/New_York"}) {
		t.Errorf("When = %+v", a.When)
	}
	if a.Action.Type != "exec" || strings.Join(a.Action.Argv, " ") != "make backup" || a.Action.After != "sleep_if_woken" {
		t.Errorf("Action = %+v", a.Action)
	}
	if a.Action.Timeout == nil || *a.Action.Timeout != 600 {
		t.Errorf("Action.Timeout = %v, want 600", a.Action.Timeout)
	}
	wantNext := time.Date(2026, 12, 5, 8, 0, 0, 0, time.UTC)
	if a.NextRunAt == nil || !a.NextRunAt.Equal(wantNext) {
		t.Errorf("NextRunAt = %v, want %v", a.NextRunAt, wantNext)
	}
	if len(a.NextRuns) != 2 || !a.NextRuns[0].Equal(wantNext) {
		t.Errorf("NextRuns = %v", a.NextRuns)
	}
	if a.LastScheduledAt != nil || a.LastSkippedAt != nil || a.LastSkipReason != "" || a.LastError != "" {
		t.Errorf("null fields not left empty: %+v", a)
	}
	if a.LastExitCode == nil || *a.LastExitCode != 0 {
		t.Errorf("LastExitCode = %v, want 0", a.LastExitCode)
	}
	if !a.CreatedAt.Equal(time.Date(2026, 12, 1, 12, 0, 0, 0, time.UTC)) {
		t.Errorf("CreatedAt = %v", a.CreatedAt)
	}
}

func TestListAutomationsEmpty(t *testing.T) {
	client, _ := fakeAutomationServer(t, http.StatusOK, `{"data": []}`)

	automations, err := client.ListAutomations(context.Background(), "my-sprite")
	if err != nil {
		t.Fatalf("ListAutomations: %v", err)
	}
	if len(automations) != 0 {
		t.Fatalf("got %d automations, want 0", len(automations))
	}
}

func TestGetAutomation(t *testing.T) {
	client, seen := fakeAutomationServer(t, http.StatusOK, `{"data": `+automationJSON+`}`)

	a, err := client.Sprite("my-sprite").GetAutomation(context.Background(), "nightly")
	if err != nil {
		t.Fatalf("GetAutomation: %v", err)
	}
	if seen.method != http.MethodGet || seen.path != "/v1/sprites/my-sprite/automations/nightly" {
		t.Fatalf("request = %s %s", seen.method, seen.path)
	}
	if a.Name != "nightly" {
		t.Errorf("Name = %q", a.Name)
	}
}

func TestPutAutomationSendsOnlySetFields(t *testing.T) {
	timeout := 600
	enabled := false
	tests := []struct {
		name string
		req  *AutomationRequest
		want string
	}{
		{
			name: "create exec",
			req: &AutomationRequest{
				When:   &AutomationTrigger{Type: "cron", Expression: "0 3 * * *", Timezone: "America/New_York"},
				Action: &AutomationAction{Type: "exec", Argv: []string{"make", "backup"}, After: "sleep_if_woken", Timeout: &timeout},
			},
			want: `{"when":{"type":"cron","expression":"0 3 * * *","timezone":"America/New_York"},"action":{"type":"exec","argv":["make","backup"],"timeout":600,"after":"sleep_if_woken"}}`,
		},
		{
			name: "create wake without timezone",
			req: &AutomationRequest{
				When:   &AutomationTrigger{Type: "cron", Expression: "0 9 * * MON-FRI"},
				Action: &AutomationAction{Type: "wake"},
			},
			want: `{"when":{"type":"cron","expression":"0 9 * * MON-FRI"},"action":{"type":"wake"}}`,
		},
		{
			name: "pause",
			req:  &AutomationRequest{Enabled: &enabled},
			want: `{"enabled":false}`,
		},
		{
			name: "nil request",
			req:  nil,
			want: `{}`,
		},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			client, seen := fakeAutomationServer(t, http.StatusOK, `{"data": `+automationJSON+`}`)

			a, err := client.PutAutomation(context.Background(), "my-sprite", "nightly", tt.req)
			if err != nil {
				t.Fatalf("PutAutomation: %v", err)
			}
			if seen.method != http.MethodPut || seen.path != "/v1/sprites/my-sprite/automations/nightly" {
				t.Fatalf("request = %s %s", seen.method, seen.path)
			}
			if seen.body != tt.want {
				t.Errorf("body = %s\nwant   %s", seen.body, tt.want)
			}
			if a.Name != "nightly" {
				t.Errorf("Name = %q", a.Name)
			}
		})
	}
}

func TestDeleteAutomation(t *testing.T) {
	client, seen := fakeAutomationServer(t, http.StatusNoContent, "")

	if err := client.Sprite("my-sprite").DeleteAutomation(context.Background(), "nightly"); err != nil {
		t.Fatalf("DeleteAutomation: %v", err)
	}
	if seen.method != http.MethodDelete || seen.path != "/v1/sprites/my-sprite/automations/nightly" {
		t.Fatalf("request = %s %s", seen.method, seen.path)
	}
}

func TestRunAutomation(t *testing.T) {
	client, seen := fakeAutomationServer(t, http.StatusAccepted, `{"data": `+automationJSON+`}`)

	a, err := client.Sprite("my-sprite").RunAutomation(context.Background(), "nightly")
	if err != nil {
		t.Fatalf("RunAutomation: %v", err)
	}
	if seen.method != http.MethodPost || seen.path != "/v1/sprites/my-sprite/automations/nightly/run" {
		t.Fatalf("request = %s %s", seen.method, seen.path)
	}
	if a.Name != "nightly" {
		t.Errorf("Name = %q", a.Name)
	}
}

func TestAutomationNameIsEscaped(t *testing.T) {
	client, seen := fakeAutomationServer(t, http.StatusOK, `{"data": `+automationJSON+`}`)

	if _, err := client.GetAutomation(context.Background(), "my-sprite", "a/b?c"); err != nil {
		t.Fatalf("GetAutomation: %v", err)
	}
	if seen.path != "/v1/sprites/my-sprite/automations/a%2Fb%3Fc" {
		t.Fatalf("path = %s", seen.path)
	}
}

func TestAutomationErrorsIncludeStatusAndRequestID(t *testing.T) {
	const body = `{"error":{"code":"invalid_automation","message":"timeout must be 1 to 86400 seconds"}}`
	operations := []struct {
		name string
		run  func(*Sprite) error
	}{
		{"list", func(s *Sprite) error { _, err := s.ListAutomations(context.Background()); return err }},
		{"get", func(s *Sprite) error { _, err := s.GetAutomation(context.Background(), "nightly"); return err }},
		{"put", func(s *Sprite) error {
			_, err := s.PutAutomation(context.Background(), "nightly", &AutomationRequest{})
			return err
		}},
		{"delete", func(s *Sprite) error { return s.DeleteAutomation(context.Background(), "nightly") }},
		{"run", func(s *Sprite) error { _, err := s.RunAutomation(context.Background(), "nightly"); return err }},
	}

	for _, op := range operations {
		t.Run(op.name, func(t *testing.T) {
			client, _ := fakeAutomationServer(t, http.StatusBadRequest, body)

			err := op.run(client.Sprite("my-sprite"))
			if err == nil {
				t.Fatal("succeeded, want error")
			}
			if !strings.Contains(err.Error(), "API returned status 400: "+body) {
				t.Errorf("error = %q, want status and body", err)
			}
			if !strings.Contains(err.Error(), "fly-request-id: req-123") {
				t.Errorf("error = %q, want request ID", err)
			}
		})
	}
}

func TestAutomationClusterSpriteKeepsSlash(t *testing.T) {
	client, seen := fakeAutomationServer(t, http.StatusOK, `{"data": []}`)

	if _, err := client.ListAutomations(context.Background(), "prod/my sprite"); err != nil {
		t.Fatalf("ListAutomations: %v", err)
	}
	if seen.path != "/v1/sprites/prod/my%20sprite/automations" {
		t.Fatalf("path = %s", seen.path)
	}
}

func TestAutomationRejectsNamesOutsideTheCollection(t *testing.T) {
	for _, name := range []string{"", ".", ".."} {
		t.Run(name, func(t *testing.T) {
			client, seen := fakeAutomationServer(t, http.StatusOK, `{"data": `+automationJSON+`}`)
			ctx := context.Background()

			if _, err := client.GetAutomation(ctx, "my-sprite", name); err == nil {
				t.Error("GetAutomation succeeded, want error")
			}
			if _, err := client.PutAutomation(ctx, "my-sprite", name, nil); err == nil {
				t.Error("PutAutomation succeeded, want error")
			}
			if err := client.DeleteAutomation(ctx, "my-sprite", name); err == nil {
				t.Error("DeleteAutomation succeeded, want error")
			}
			if _, err := client.RunAutomation(ctx, "my-sprite", name); err == nil {
				t.Error("RunAutomation succeeded, want error")
			}
			if seen.method != "" {
				t.Errorf("sent %s %s, want no request", seen.method, seen.path)
			}
		})
	}
}
