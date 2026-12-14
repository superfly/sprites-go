package sprites

import (
	"bytes"
	"encoding/json"
	"fmt"
	"mime"
	"net/http"
	"strings"
)

// Error is a failed response, or an error event in a stream.
type Error struct {
	StatusCode int
	RequestID  string
	Code       string
	Message    string
	Retryable  bool
	Details    map[string]any
	Header     http.Header
	Body       []byte

	typed error
}

// statusError is the type of the SDK errors.
type statusError int

func (s statusError) Error() string {
	return "sprites: " + strings.ToLower(http.StatusText(int(s)))
}

func (e *Error) Is(target error) bool {
	status, ok := target.(statusError)
	return ok && int(status) == e.StatusCode
}

func (e *Error) Unwrap() error {
	return e.typed
}

// errorType describes a typed error a method can return.
type errorType struct {
	status    int
	mediaType string
	literals  map[string]any
	value     func() error
}

// match decodes body as t, or returns nil if the response is not one.
func (t errorType) match(resp *http.Response, body []byte) error {
	mediaType, _, _ := mime.ParseMediaType(resp.Header.Get("Content-Type"))
	if resp.StatusCode != t.status || mediaType != t.mediaType {
		return nil
	}

	if len(t.literals) > 0 {
		var fields map[string]any
		if json.Unmarshal(body, &fields) != nil {
			return nil
		}
		for name, value := range t.literals {
			if fields[name] != value {
				return nil
			}
		}
	}

	value := t.value()
	if json.Unmarshal(body, value) != nil {
		return nil
	}

	return value
}

func (e *Error) Error() string {
	var b strings.Builder

	fmt.Fprintf(&b, "sprites: %d %s", e.StatusCode, http.StatusText(e.StatusCode))
	if e.Code != "" {
		fmt.Fprintf(&b, " (%s)", e.Code)
	}
	if e.Message != "" {
		fmt.Fprintf(&b, ": %s", e.Message)
	}
	if e.RequestID != "" {
		fmt.Fprintf(&b, " [request %s]", e.RequestID)
	}

	return b.String()
}

func newError(resp *http.Response, body []byte, types []errorType) *Error {
	e := &Error{
		StatusCode: resp.StatusCode,
		RequestID:  resp.Header.Get("X-Request-Id"),
		Header:     resp.Header,
	}
	e.parse(body)
	for _, t := range types {
		if e.typed = t.match(resp, body); e.typed != nil {
			break
		}
	}

	return e
}

// eventError builds an Error from a stream's error event.
func eventError(data []byte) error {
	e := &Error{}
	e.parse(bytes.Clone(data))

	return e
}

// parse fills in e from any error body the API sends.
func (e *Error) parse(body []byte) {
	e.Body = body
	var payload struct {
		Error     json.RawMessage `json:"error"`
		Message   string          `json:"message"`
		Code      string          `json:"code"`
		Detail    string          `json:"detail"`
		Retryable bool            `json:"retryable"`
		Details   map[string]any  `json:"details"`
	}
	if json.Unmarshal(body, &payload) != nil {
		e.Message = strings.TrimSpace(string(body))
		return
	}

	e.Code, e.Retryable, e.Details = payload.Code, payload.Retryable, payload.Details
	var nested struct {
		Code      string         `json:"code"`
		Message   string         `json:"message"`
		RequestID string         `json:"request_id"`
		Details   map[string]any `json:"details"`
	}
	var text string
	switch {
	case json.Unmarshal(payload.Error, &nested) == nil:
		if nested.Code != "" {
			e.Code = nested.Code
		}
		e.Message = nested.Message
		if nested.Details != nil {
			e.Details = nested.Details
		}
		if e.RequestID == "" {
			e.RequestID = nested.RequestID
		}
	case json.Unmarshal(payload.Error, &text) == nil:
		e.Message = text
	}
	for _, message := range []string{payload.Message, payload.Detail} {
		if message != "" {
			e.Message = message
			break
		}
	}
}
