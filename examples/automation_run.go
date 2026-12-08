// Example: Run Automation
// Endpoint: POST /v1/sprites/{name}/automations/{automation_name}/run
package main

import (
	"context"
	"encoding/json"
	"fmt"
	"log"
	"os"

	sprites "github.com/superfly/sprites-go"
)

func main() {
	token := os.Getenv("SPRITE_TOKEN")
	spriteName := os.Getenv("SPRITE_NAME")
	automationName := os.Getenv("AUTOMATION_NAME")

	client := sprites.New(token)
	sprite := client.Sprite(spriteName)

	automation, err := sprite.RunAutomation(context.Background(), automationName)
	if err != nil {
		log.Fatal(err)
	}

	out, _ := json.MarshalIndent(automation, "", "  ")
	fmt.Println(string(out))
}
