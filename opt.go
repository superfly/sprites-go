package sprites

import (
	"bytes"
	"encoding/json"
)

// Opt is an optional request field: unset, null, or a value.
type Opt[T any] struct {
	value T
	state optState
}

type optState uint8

const (
	optUnset optState = iota
	optNull
	optValue
)

// Some returns an Opt holding value.
func Some[T any](value T) Opt[T] {
	return Opt[T]{value: value, state: optValue}
}

// Null returns an Opt that sends JSON null.
func Null[T any]() Opt[T] {
	return Opt[T]{state: optNull}
}

// Get returns the value and whether o holds one.
func (o Opt[T]) Get() (T, bool) {
	return o.value, o.state == optValue
}

// Or returns the value, or fallback if o holds none.
func (o Opt[T]) Or(fallback T) T {
	if v, ok := o.Get(); ok {
		return v
	}
	return fallback
}

// IsNull reports whether o is null.
func (o Opt[T]) IsNull() bool {
	return o.state == optNull
}

// IsZero reports whether o is unset, so omitzero leaves it out.
func (o Opt[T]) IsZero() bool {
	return o.state == optUnset
}

func (o Opt[T]) MarshalJSON() ([]byte, error) {
	if o.state != optValue {
		return []byte("null"), nil
	}
	return json.Marshal(o.value)
}

func (o *Opt[T]) UnmarshalJSON(data []byte) error {
	if bytes.Equal(bytes.TrimSpace(data), []byte("null")) {
		*o = Null[T]()
		return nil
	}

	var value T
	if err := json.Unmarshal(data, &value); err != nil {
		return err
	}
	*o = Some(value)

	return nil
}

// jsonKind reports the kind of a JSON value from its first byte.
func jsonKind(data []byte) byte {
	data = bytes.TrimSpace(data)
	if len(data) == 0 {
		return 0
	}

	switch data[0] {
	case 't', 'f':
		return 'b'
	case '"':
		return 's'
	case '{':
		return 'o'
	case '[':
		return 'a'
	case 'n':
		return 'n'
	default:
		return '0'
	}
}

// mapSlice applies f to each element of s. A nil s stays nil.
func mapSlice[A, B any](s []A, f func(A) B) []B {
	if s == nil {
		return nil
	}

	out := make([]B, len(s))
	for i, v := range s {
		out[i] = f(v)
	}

	return out
}
