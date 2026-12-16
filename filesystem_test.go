package sprites

import (
	"encoding/json"
	"errors"
	"io/fs"
	"net/http"
	"net/http/httptest"
	"path"
	"strings"
	"testing"
	"time"
)

// fakeListServer mimics the server's /fs/list: a directory lists its children,
// a file lists itself, and a missing path is a 404.
func fakeListServer(t *testing.T, tree map[string]fsEntry) *httptest.Server {
	t.Helper()
	return httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if !strings.HasSuffix(r.URL.Path, "/fs/list") {
			http.NotFound(w, r)
			return
		}
		p := r.URL.Query().Get("path")
		if !path.IsAbs(p) {
			p = path.Join(r.URL.Query().Get("workingDir"), p)
		}
		p = path.Clean(p)

		self, ok := tree[p]
		if p != "/" && !ok {
			w.WriteHeader(http.StatusNotFound)
			_ = json.NewEncoder(w).Encode(map[string]string{"error": "no such file or directory", "path": p})
			return
		}

		entries := []fsEntry{}
		if p != "/" && !self.IsDir {
			entries = append(entries, self)
		} else {
			for childPath, e := range tree {
				if path.Dir(childPath) == p && childPath != p {
					entries = append(entries, e)
				}
			}
		}
		_ = json.NewEncoder(w).Encode(fsListResponse{Path: p, Entries: entries, Count: len(entries)})
	}))
}

func dirEntry(p string) fsEntry {
	return fsEntry{Name: path.Base(p), Path: p, Type: "directory", Mode: "0755", IsDir: true, ModTime: time.Unix(1, 0)}
}

func fileEntry(p string, size int64) fsEntry {
	return fsEntry{Name: path.Base(p), Path: p, Type: "file", Mode: "0644", Size: size, ModTime: time.Unix(2, 0)}
}

func testFS(t *testing.T, tree map[string]fsEntry, workingDir string) FS {
	t.Helper()
	srv := fakeListServer(t, tree)
	t.Cleanup(srv.Close)
	// Built directly rather than via Client.Sprite, which dials a control
	// connection the fake server does not provide.
	s := &Sprite{name: "test", client: New("tok", WithBaseURL(srv.URL))}

	return s.FilesystemAt(workingDir)
}

func TestStat(t *testing.T) {
	tree := map[string]fsEntry{
		"/tmp":                  dirEntry("/tmp"),
		"/home":                 dirEntry("/home"),
		"/home/sprite":          dirEntry("/home/sprite"),
		"/home/sprite/bin":      dirEntry("/home/sprite/bin"),
		"/home/sprite/app.txt":  fileEntry("/home/sprite/app.txt", 42),
		"/home/sprite/src":      dirEntry("/home/sprite/src"),
		"/home/sprite/src/a.go": fileEntry("/home/sprite/src/a.go", 7),
	}
	fsys := testFS(t, tree, "/home/sprite")

	tests := []struct {
		name    string
		path    string
		wantDir bool
		want    string // expected Name()
		size    int64
	}{
		// An empty directory lists no children. It must still stat as itself.
		{name: "empty dir", path: "/tmp", wantDir: true, want: "tmp"},
		{name: "empty dir relative", path: "bin", wantDir: true, want: "bin"},
		// A non-empty directory must report its own info, not its first child's.
		{name: "non-empty dir", path: "/home/sprite/src", wantDir: true, want: "src"},
		{name: "file", path: "/home/sprite/app.txt", want: "app.txt", size: 42},
		{name: "file relative", path: "src/a.go", want: "a.go", size: 7},
		{name: "root", path: "/", wantDir: true, want: "/"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			info, err := fsys.Stat(tt.path)
			if err != nil {
				t.Fatalf("Stat(%q): %v", tt.path, err)
			}
			if info.IsDir() != tt.wantDir {
				t.Errorf("IsDir() = %v, want %v", info.IsDir(), tt.wantDir)
			}
			if info.Name() != tt.want {
				t.Errorf("Name() = %q, want %q", info.Name(), tt.want)
			}
			if !tt.wantDir && info.Size() != tt.size {
				t.Errorf("Size() = %d, want %d", info.Size(), tt.size)
			}
		})
	}
}

func TestStatMissing(t *testing.T) {
	fsys := testFS(t, map[string]fsEntry{"/tmp": dirEntry("/tmp")}, "/")
	for _, p := range []string{"/nope", "/tmp/nope", "/nope/deeper"} {
		if _, err := fsys.Stat(p); !errors.Is(err, fs.ErrNotExist) {
			t.Errorf("Stat(%q) err = %v, want fs.ErrNotExist", p, err)
		}
	}
}

func TestFilesystemErrorsPreserveHTTPStatus(t *testing.T) {
	const name = "/tmp/app.conf"

	operations := []struct {
		name string
		op   string
		run  func(FS) error
	}{
		{name: "stat", op: "stat", run: func(fsys FS) error { _, err := fsys.Stat(name); return err }},
		{name: "read", op: "read", run: func(fsys FS) error { _, err := fsys.ReadFile(name); return err }},
		{name: "readdir", op: "readdir", run: func(fsys FS) error { _, err := fsys.ReadDir(name); return err }},
		{name: "write", op: "write", run: func(fsys FS) error { return fsys.WriteFile(name, []byte("contents"), 0o644) }},
		{name: "remove", op: "remove", run: func(fsys FS) error { return fsys.Remove(name) }},
		{name: "rename", op: "rename", run: func(fsys FS) error { return fsys.Rename(name, name+".new") }},
		{name: "copy", op: "copy", run: func(fsys FS) error { return fsys.Copy(name, name+".copy") }},
		{name: "chmod", op: "chmod", run: func(fsys FS) error { return fsys.Chmod(name, 0o600) }},
	}

	responses := []struct {
		name       string
		statusCode int
		body       string
		message    string
		code       string
		maxBytes   int64
	}{
		{
			name: "structured error", statusCode: http.StatusRequestEntityTooLarge,
			body:    `{"error":{"code":"file_too_large","message":"Too large","details":{"max_bytes":4294967297}}}`,
			message: "Too large", code: "file_too_large", maxBytes: 4294967297,
		},
		{
			name: "invalid limit", statusCode: http.StatusRequestEntityTooLarge,
			body:    `{"error":{"code":"file_too_large","message":"Too large","details":{"max_bytes":"12"}}}`,
			message: "Too large", code: "file_too_large",
		},
		{name: "JSON error", statusCode: http.StatusBadGateway, body: `{"error":"service unavailable"}`, message: "service unavailable"},
		{name: "empty error", statusCode: http.StatusServiceUnavailable, message: "HTTP 503"},
		{name: "malformed error", statusCode: http.StatusInternalServerError, body: "not JSON", message: "HTTP 500"},
		{name: "empty JSON error", statusCode: http.StatusBadRequest, body: `{}`, message: "HTTP 400"},
	}

	for _, response := range responses {
		t.Run(response.name, func(t *testing.T) {
			for _, operation := range operations {
				t.Run(operation.name, func(t *testing.T) {
					srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, _ *http.Request) {
						w.Header().Set("Fly-Request-Id", "fly-123")
						w.WriteHeader(response.statusCode)
						_, _ = w.Write([]byte(response.body))
					}))
					t.Cleanup(srv.Close)

					s := &Sprite{name: "test", client: New("tok", WithBaseURL(srv.URL))}
					err := operation.run(s.Filesystem())
					if err == nil {
						t.Fatal("filesystem operation succeeded, want error")
					}

					wantError := operation.op + " " + name + ": " + response.message
					if err.Error() != wantError {
						t.Fatalf("filesystem error = %q, want %q", err, wantError)
					}

					var pathErr *fs.PathError
					if !errors.As(err, &pathErr) || pathErr.Op != operation.op || pathErr.Path != name {
						t.Errorf("filesystem error = %#v, want %s PathError for %s", err, operation.op, name)
					}

					var apiErr *APIError
					if !errors.As(err, &apiErr) {
						t.Fatalf("filesystem error = %T, want wrapped *APIError", err)
					}
					if apiErr.ErrorCode != response.code || apiErr.MaxBytes != response.maxBytes {
						t.Errorf("got code %q, limit %d, want %q, %d", apiErr.ErrorCode, apiErr.MaxBytes, response.code, response.maxBytes)
					}
					if apiErr.StatusCode != response.statusCode {
						t.Errorf("APIError.StatusCode = %d, want %d", apiErr.StatusCode, response.statusCode)
					}
					if apiErr.RequestID != "fly-123" {
						t.Errorf("APIError.RequestID = %q, want %q", apiErr.RequestID, "fly-123")
					}
				})
			}
		})
	}
}

func TestFilesystemNotFoundBehaviorIsUnchanged(t *testing.T) {
	const name = "/tmp/missing"

	operations := []struct {
		name string
		run  func(FS) error
	}{
		{name: "open", run: func(fsys FS) error { _, err := fsys.Open(name); return err }},
		{name: "stat", run: func(fsys FS) error { _, err := fsys.Stat(name); return err }},
		{name: "read", run: func(fsys FS) error { _, err := fsys.ReadFile(name); return err }},
		{name: "readdir", run: func(fsys FS) error { _, err := fsys.ReadDir(name); return err }},
		{name: "remove", run: func(fsys FS) error { return fsys.Remove(name) }},
		{name: "remove all", run: func(fsys FS) error { return fsys.RemoveAll(name) }},
		{name: "rename", run: func(fsys FS) error { return fsys.Rename(name, name+".new") }},
		{name: "copy", run: func(fsys FS) error { return fsys.Copy(name, name+".copy") }},
		{name: "chmod", run: func(fsys FS) error { return fsys.Chmod(name, 0o600) }},
	}

	for _, operation := range operations {
		t.Run(operation.name, func(t *testing.T) {
			srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, _ *http.Request) {
				w.WriteHeader(http.StatusNotFound)
				_, _ = w.Write([]byte(`{"error":"file does not exist"}`))
			}))
			t.Cleanup(srv.Close)

			s := &Sprite{name: "test", client: New("tok", WithBaseURL(srv.URL))}
			err := operation.run(s.Filesystem())
			if !errors.Is(err, fs.ErrNotExist) {
				t.Fatalf("filesystem error = %v, want fs.ErrNotExist", err)
			}

			var apiErr *APIError
			if errors.As(err, &apiErr) {
				t.Fatalf("filesystem error unexpectedly wraps APIError: %#v", apiErr)
			}
		})
	}
}
