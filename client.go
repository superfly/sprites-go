package sprites

const APIVersion = "2026-12-01"

const defaultBaseURL = "https://api.sprites.dev/v1"

const userAgentProduct = "sprites-go"

type Client struct {
	Sprites       *SpritesService
	Changefeed    *ChangefeedService
	ServiceGrants *ServiceGrantsService
	Connectors    *ConnectorsService
	Tokens        *TokensService
	Organization  *OrganizationService
	Usage         *UsageService
	config        config
}

func NewClient(opts ...Option) *Client {
	c := &Client{config: newConfig(defaultBaseURL, opts)}
	c.Sprites = &SpritesService{client: c, KeepAwake: &KeepAwakeService{client: c}, Checkpoints: &CheckpointsService{client: c}, Exec: &ExecService{client: c}, Files: &FilesService{client: c}, NetworkPolicy: &NetworkPolicyService{client: c}, Services: &ServicesService{client: c}, Automations: &AutomationsService{client: c}, ServiceGrants: &SpriteServiceGrantsService{client: c}}
	c.Changefeed = &ChangefeedService{client: c}
	c.ServiceGrants = &ServiceGrantsService{client: c}
	c.Connectors = &ConnectorsService{client: c}
	c.Tokens = &TokensService{client: c}
	c.Organization = &OrganizationService{client: c}
	c.Usage = &UsageService{client: c}
	return c
}

// An organization token from the Fly.io dashboard, or one minted with `POST /v1/tokens`.
func WithToken(token string) Option {
	return withCredential("bearerAuth", "Authorization", "Bearer "+token)
}

var (
	ErrBadRequest           error = statusError(400)
	ErrUnauthorized         error = statusError(401)
	ErrPaymentRequired      error = statusError(402)
	ErrForbidden            error = statusError(403)
	ErrNotFound             error = statusError(404)
	ErrConflict             error = statusError(409)
	ErrContentTooLarge      error = statusError(413)
	ErrUnprocessableContent error = statusError(422)
	ErrTooManyRequests      error = statusError(429)
	ErrInternalServerError  error = statusError(500)
	ErrBadGateway           error = statusError(502)
	ErrServiceUnavailable   error = statusError(503)
)
