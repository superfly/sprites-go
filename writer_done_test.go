package sprites

import (
	"testing"
	"time"
)

func TestSignalReturnsAfterWriterExited(t *testing.T) {
	// A failed ping stops the writer before the adapter's owner calls Close.
	a := &wsAdapter{
		writeChan:  make(chan writeRequest),
		writerDone: make(chan struct{}),
		done:       make(chan struct{}),
	}
	close(a.writerDone)
	defer close(a.done)
	result := make(chan error, 1)
	go func() {
		result <- (&wsCmd{adapter: a}).Signal("INT")
	}()
	select {
	case err := <-result:
		if err == nil {
			t.Fatal("signal succeeded after writer exited")
		}
	case <-time.After(time.Second):
		t.Fatal("signal blocked after writer exited")
	}
}
