package sprites

import (
	"bufio"
	"bytes"
	"encoding/json"
	"errors"
	"io"
	"iter"
	"net/http"
)

// maxStreamLine is the longest event a Stream reads.
const maxStreamLine = 16 << 20

// Stream reads the events of an NDJSON response.
type Stream[T any] struct {
	status    int
	requestID string
	body      io.ReadCloser
	scanner   *bufio.Scanner
	decode    func([]byte) (T, error)
	current   T
	err       error
}

func newStream[T any](resp *http.Response, decode func([]byte) (T, error)) *Stream[T] {
	scanner := bufio.NewScanner(resp.Body)
	scanner.Buffer(make([]byte, 0, 64<<10), maxStreamLine)
	return &Stream[T]{
		status:    resp.StatusCode,
		requestID: resp.Header.Get("X-Request-Id"),
		body:      resp.Body,
		scanner:   scanner,
		decode:    decode,
	}
}

// Next advances to the next event, returning false at the end or on an error.
func (s *Stream[T]) Next() bool {
	if s.err != nil {
		return false
	}

	for s.scanner.Scan() {
		line := bytes.TrimSpace(s.scanner.Bytes())
		if len(line) == 0 {
			continue
		}
		s.current, s.err = s.decode(line)
		var e *Error
		if errors.As(s.err, &e) && e.StatusCode == 0 {
			e.StatusCode = s.status
			if e.RequestID == "" {
				e.RequestID = s.requestID
			}
		}
		return s.err == nil
	}
	s.err = s.scanner.Err()

	return false
}

// Current returns the event Next advanced to.
func (s *Stream[T]) Current() T {
	return s.current
}

// Err returns the error that stopped the stream, if any.
func (s *Stream[T]) Err() error {
	return s.err
}

// Close closes the response body.
func (s *Stream[T]) Close() error {
	return s.body.Close()
}

// All iterates over the remaining events and closes the stream.
func (s *Stream[T]) All() iter.Seq2[T, error] {
	return func(yield func(T, error) bool) {
		defer s.Close()
		for s.Next() {
			if !yield(s.current, nil) {
				return
			}
		}
		if s.err != nil {
			var zero T
			yield(zero, s.err)
		}
	}
}

// UnknownEvent is an event of a type this package does not know.
type UnknownEvent struct {
	Type string
	JSON json.RawMessage
}

func decodeEvent[T any](data []byte) (*T, error) {
	value := new(T)
	if err := json.Unmarshal(data, value); err != nil {
		return nil, err
	}

	return value, nil
}

// eventField returns the string field named field, or "" if there is none.
func eventField(data []byte, field string) (string, error) {
	var fields map[string]json.RawMessage
	if err := json.Unmarshal(data, &fields); err != nil {
		return "", err
	}

	var value string
	if raw, ok := fields[field]; ok {
		if err := json.Unmarshal(raw, &value); err != nil {
			return "", err
		}
	}

	return value, nil
}

// unknownEvent returns an UnknownEvent holding a copy of data.
func unknownEvent(kind string, data []byte) *UnknownEvent {
	return &UnknownEvent{Type: kind, JSON: bytes.Clone(data)}
}
