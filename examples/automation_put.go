// Example: Create or Update Automation
// Endpoint: PUT /v1/sprites/{name}/automations/{automation_name}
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

	// Run a backup at 03:00 New York time every day, then sleep the sprite
	// again if the run woke it.
	timeout := 600
	automation, err := sprite.PutAutomation(context.Background(), automationName, &sprites.AutomationRequest{
		When: &sprites.AutomationTrigger{
			Type:       "cron",
			Expression: "0 3 * * *",
			Timezone:   "America/New_York",
		},
		Action: &sprites.AutomationAction{
			Type:    "exec",
			Argv:    []string{"/home/sprite/backup.sh"},
			After:   "sleep_if_woken",
			Timeout: &timeout,
		},
	})
	if err != nil {
		log.Fatal(err)
	}

	out, _ := json.MarshalIndent(automation, "", "  ")
	fmt.Println(string(out))
}
