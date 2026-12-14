package sprites

import (
	"context"
	"iter"
	"net/url"
)

type ServiceGrantsAPI interface {
	List(ctx context.Context, params ServiceGrantListParams, opts ...Option) (*ServiceGrantPage, error)
	ListAll(ctx context.Context, params ServiceGrantListParams, opts ...Option) iter.Seq2[*ServiceGrant, error]
	Create(ctx context.Context, params ServiceGrantParams, opts ...Option) (*Stream[ServiceGrantStreamEvent], error)
	Get(ctx context.Context, serviceName string, id string, opts ...Option) (*ServiceGrantResponse, error)
	Replace(ctx context.Context, serviceName string, id string, params ServiceGrantParams, opts ...Option) (*Stream[ServiceGrantStreamEvent], error)
	Update(ctx context.Context, serviceName string, id string, params ServiceGrantParams, opts ...Option) (*Stream[ServiceGrantStreamEvent], error)
	Delete(ctx context.Context, serviceName string, id string, opts ...Option) (*Stream[ServiceGrantDeleteEvent], error)
}

var _ ServiceGrantsAPI = (*ServiceGrantsService)(nil)

type ServiceGrantsService struct {
	client *Client
}

// List service grants
func (s *ServiceGrantsService) List(ctx context.Context, params ServiceGrantListParams, opts ...Option) (*ServiceGrantPage, error) {
	resp, err := s.client.send(ctx, request{
		method:   "GET",
		path:     "/service-grants",
		query:    params.query(),
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[ServiceGrantPage](resp)
}

// ListAll iterates over the results of List, fetching each page as it goes.
func (s *ServiceGrantsService) ListAll(ctx context.Context, params ServiceGrantListParams, opts ...Option) iter.Seq2[*ServiceGrant, error] {
	return func(yield func(*ServiceGrant, error) bool) {
		for {
			page, err := s.List(ctx, params, opts...)
			if err != nil {
				yield(nil, err)
				return
			}
			for i := range page.Data {
				if !yield(&page.Data[i], nil) {
					return
				}
			}
			var next string
			if page.Pagination != nil && page.Pagination.NextPageToken != nil {
				next = *page.Pagination.NextPageToken
			}
			if next == "" {
				return
			}
			params.PageToken = Some(next)
		}
	}
}

// Create a service grant
//
// Applies across the organization. Uses label selectors.
func (s *ServiceGrantsService) Create(ctx context.Context, params ServiceGrantParams, opts ...Option) (*Stream[ServiceGrantStreamEvent], error) {
	resp, err := s.client.send(ctx, request{
		method:   "POST",
		path:     "/service-grants",
		body:     params,
		accept:   "application/x-ndjson",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return newStream(resp, decodeServiceGrantStreamEvent), nil
}

// Get a service grant
func (s *ServiceGrantsService) Get(ctx context.Context, serviceName string, id string, opts ...Option) (*ServiceGrantResponse, error) {
	resp, err := s.client.send(ctx, request{
		method:   "GET",
		path:     "/service-grants/" + url.PathEscape(serviceName) + "/" + url.PathEscape(id),
		accept:   "application/json",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return decodeJSON[ServiceGrantResponse](resp)
}

// Replace a service grant
func (s *ServiceGrantsService) Replace(ctx context.Context, serviceName string, id string, params ServiceGrantParams, opts ...Option) (*Stream[ServiceGrantStreamEvent], error) {
	resp, err := s.client.send(ctx, request{
		method:   "PUT",
		path:     "/service-grants/" + url.PathEscape(serviceName) + "/" + url.PathEscape(id),
		body:     params,
		accept:   "application/x-ndjson",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return newStream(resp, decodeServiceGrantStreamEvent), nil
}

// Update a service grant
func (s *ServiceGrantsService) Update(ctx context.Context, serviceName string, id string, params ServiceGrantParams, opts ...Option) (*Stream[ServiceGrantStreamEvent], error) {
	resp, err := s.client.send(ctx, request{
		method:   "PATCH",
		path:     "/service-grants/" + url.PathEscape(serviceName) + "/" + url.PathEscape(id),
		body:     params,
		accept:   "application/x-ndjson",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return newStream(resp, decodeServiceGrantStreamEvent), nil
}

// Delete a service grant
func (s *ServiceGrantsService) Delete(ctx context.Context, serviceName string, id string, opts ...Option) (*Stream[ServiceGrantDeleteEvent], error) {
	resp, err := s.client.send(ctx, request{
		method:   "DELETE",
		path:     "/service-grants/" + url.PathEscape(serviceName) + "/" + url.PathEscape(id),
		accept:   "application/x-ndjson",
		security: []string{"bearerAuth"},
	}, opts)
	if err != nil {
		return nil, err
	}
	return newStream(resp, decodeServiceGrantDeleteEvent), nil
}
