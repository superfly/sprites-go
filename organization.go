package sprites

import (
	"context"
)

type OrganizationAPI interface {
	Settings(ctx context.Context, opts ...Option) (*OrganizationSettings, error)
}

var _ OrganizationAPI = (*OrganizationService)(nil)

type OrganizationService struct {
	client *Client
}

// Get organization settings
func (s *OrganizationService) Settings(ctx context.Context, opts ...Option) (*OrganizationSettings, error) {
	resp, err := s.client.send(ctx, request{
		method:   "GET",
		path:     "/organization/settings",
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[OrganizationSettings](resp)
}
