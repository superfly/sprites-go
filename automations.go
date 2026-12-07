package sprites

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"net/url"
	"strings"
)

// automationsURL returns the automations collection URL for a sprite. A
// spriteName of the form "cluster/name" keeps its slash unescaped, since the
// API addresses a sprite outside the default cluster with two path segments.
func (c *Client) automationsURL(spriteName string) string {
	segments := strings.Split(spriteName, "/")
	for i, segment := range segments {
		segments[i] = url.PathEscape(segment)
	}

	return fmt.Sprintf("%s/v1/sprites/%s/automations", c.baseURL, strings.Join(segments, "/"))
}

// automationURL returns the URL of one automation, or an error when
// automationName is empty or a dot segment, which would address the
// collection or a path outside it.
func (c *Client) automationURL(spriteName, automationName string) (string, error) {
	switch automationName {
	case "", ".", "..":
		return "", fmt.Errorf("invalid automation name %q", automationName)
	}

	return c.automationsURL(spriteName) + "/" + url.PathEscape(automationName), nil
}

// doAutomationRequest sends an automations API request with an optional JSON
// body, checks for wantStatus, and decodes the response's "data" field into
// out when out is not nil.
func (c *Client) doAutomationRequest(ctx context.Context, method, endpoint string, body any, wantStatus int, out any) error {
	var reader io.Reader
	if body != nil {
		jsonData, err := json.Marshal(body)
		if err != nil {
			return fmt.Errorf("failed to marshal request: %w", err)
		}
		reader = bytes.NewReader(jsonData)
	}

	httpReq, err := http.NewRequestWithContext(ctx, method, endpoint, reader)
	if err != nil {
		return fmt.Errorf("failed to create request: %w", err)
	}

	httpReq.Header.Set("Authorization", fmt.Sprintf("Bearer %s", c.token))
	if body != nil {
		httpReq.Header.Set("Content-Type", "application/json")
	}

	resp, err := c.httpClient.Do(httpReq)
	if err != nil {
		return fmt.Errorf("failed to make request: %w", err)
	}
	defer resp.Body.Close()

	if resp.StatusCode != wantStatus {
		respBody, _ := io.ReadAll(resp.Body)
		return StatusError(resp, respBody)
	}

	if out == nil {
		return nil
	}

	envelope := struct {
		Data any `json:"data"`
	}{Data: out}
	if err := json.NewDecoder(resp.Body).Decode(&envelope); err != nil {
		return fmt.Errorf("failed to parse response: %w", err)
	}

	return nil
}

// ListAutomations retrieves all automations for a sprite
func (c *Client) ListAutomations(ctx context.Context, spriteName string) ([]*Automation, error) {
	var automations []*Automation
	if err := c.doAutomationRequest(ctx, http.MethodGet, c.automationsURL(spriteName), nil, http.StatusOK, &automations); err != nil {
		return nil, err
	}

	return automations, nil
}

// ListAutomations retrieves all automations for this sprite
func (s *Sprite) ListAutomations(ctx context.Context) ([]*Automation, error) {
	return s.client.ListAutomations(ctx, s.name)
}

// GetAutomation retrieves a specific automation
func (c *Client) GetAutomation(ctx context.Context, spriteName, automationName string) (*Automation, error) {
	endpoint, err := c.automationURL(spriteName, automationName)
	if err != nil {
		return nil, err
	}

	var automation Automation
	if err := c.doAutomationRequest(ctx, http.MethodGet, endpoint, nil, http.StatusOK, &automation); err != nil {
		return nil, err
	}

	return &automation, nil
}

// GetAutomation retrieves a specific automation for this sprite
func (s *Sprite) GetAutomation(ctx context.Context, automationName string) (*Automation, error) {
	return s.client.GetAutomation(ctx, s.name, automationName)
}

// PutAutomation creates an automation or updates an existing one and returns
// it as stored. On update, nil request fields keep their current values; a
// supplied When or Action replaces the whole object, except that the
// trigger's timezone is kept when omitted and cannot be changed. Creating
// requires When.
func (c *Client) PutAutomation(ctx context.Context, spriteName, automationName string, req *AutomationRequest) (*Automation, error) {
	if req == nil {
		req = &AutomationRequest{}
	}

	endpoint, err := c.automationURL(spriteName, automationName)
	if err != nil {
		return nil, err
	}

	var automation Automation
	if err := c.doAutomationRequest(ctx, http.MethodPut, endpoint, req, http.StatusOK, &automation); err != nil {
		return nil, err
	}

	return &automation, nil
}

// PutAutomation creates or updates an automation for this sprite
func (s *Sprite) PutAutomation(ctx context.Context, automationName string, req *AutomationRequest) (*Automation, error) {
	return s.client.PutAutomation(ctx, s.name, automationName, req)
}

// DeleteAutomation deletes an automation
func (c *Client) DeleteAutomation(ctx context.Context, spriteName, automationName string) error {
	endpoint, err := c.automationURL(spriteName, automationName)
	if err != nil {
		return err
	}

	return c.doAutomationRequest(ctx, http.MethodDelete, endpoint, nil, http.StatusNoContent, nil)
}

// DeleteAutomation deletes an automation for this sprite
func (s *Sprite) DeleteAutomation(ctx context.Context, automationName string) error {
	return s.client.DeleteAutomation(ctx, s.name, automationName)
}

// RunAutomation triggers an automation now, whether or not it is enabled.
// The run is accepted asynchronously; the returned automation reflects its
// state when the run was accepted, so poll GetAutomation for the result.
func (c *Client) RunAutomation(ctx context.Context, spriteName, automationName string) (*Automation, error) {
	endpoint, err := c.automationURL(spriteName, automationName)
	if err != nil {
		return nil, err
	}

	var automation Automation
	if err := c.doAutomationRequest(ctx, http.MethodPost, endpoint+"/run", nil, http.StatusAccepted, &automation); err != nil {
		return nil, err
	}

	return &automation, nil
}

// RunAutomation triggers an automation for this sprite now
func (s *Sprite) RunAutomation(ctx context.Context, automationName string) (*Automation, error) {
	return s.client.RunAutomation(ctx, s.name, automationName)
}
