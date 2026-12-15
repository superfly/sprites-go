# Sprites SDK for Go

The Sprite SDK provides an idiomatic Go API for working with Sprites.

## Installation

> [!IMPORTANT]  
> This is version of the Sprites SDK is for Sprites 2. For Sprites 1, use [version 1](https://github.com/superfly/sprites-go/tree/v1) of the SDK.

Requires Go 1.26.0 or newer.

```bash
go get github.com/superfly/sprites-go/v2
```

Note: The import path is `github.com/superfly/sprites-go` but the package name is `sprites`. You'll need to import it with an alias or the package name will be `sprites`.

## Quick Start

```go
package main

import (
	"context"
	"fmt"
	"log"
	"time"

	sprites "github.com/superfly/sprites-go/v2"
)

func main() {
	ctx := context.Background()
	client := sprites.NewClient(sprites.WithToken("your-token"))

	sprite, err := client.Sprites.Create(
		ctx,
		sprites.SpriteCreateParams{Name: "hello-sprites"},
	)
	if err != nil {
		log.Fatal(err)
	}

	cmd := client.Sprites.Exec.Command(sprite.Name, "uname", "-a")
	out, err := cmd.Output(ctx, time.Minute)
	if err != nil {
		log.Fatal(err)
	}
	fmt.Printf("%s", out)
}
```

## Connecting to ports

`Exec.Dial` connects to a TCP port from inside a Sprite and returns a `net.Conn`. `Exec.Forward` does the same for every connection a local listener accepts:

```go
l, err := net.Listen("tcp", "127.0.0.1:5432")
if err != nil {
	log.Fatal(err)
}
err = client.Sprites.Exec.Forward(ctx, sprite.Name, l, ":5432", func(err error) {
	log.Print(err) // one connection failed; the others go on
})
```

Each connection holds one of the Sprite's exec sessions, of which it runs 32 at once by default, and the Sprite's image needs `bash` and `dd`. There is no TCP half-close: when either side closes, the whole connection does.

## License

Copyright 2026 Fly.io, Inc. Licensed under the Apache License, Version 2.0. See the [LICENSE](./LICENSE) file. Version 1 of the SDK remains under the MIT License.
