// Example: Delete Automation
// Endpoint: DELETE /v1/sprites/{name}/automations/{automation_name}
package main

import (
	"context"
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

	err := sprite.DeleteAutomation(context.Background(), automationName)
	if err != nil {
		log.Fatal(err)
	}

	fmt.Printf("Automation %s deleted\n", automationName)
}
