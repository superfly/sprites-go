package sprites

type ServiceGrantDeleteEvent interface {
	isServiceGrantDeleteEvent()
}

func (*ServiceGrantDeletedEvent) isServiceGrantDeleteEvent() {}
func (*UnknownEvent) isServiceGrantDeleteEvent()             {}

func decodeServiceGrantDeleteEvent(data []byte) (ServiceGrantDeleteEvent, error) {
	kind, err := eventField(data, "type")
	if err != nil {
		return nil, err
	}
	switch kind {
	case "service_grant_deleted":
		return decodeEvent[ServiceGrantDeletedEvent](data)
	case "error":
		return nil, eventError(data)
	}
	return unknownEvent(kind, data), nil
}

type ServiceGrantStreamEvent interface {
	isServiceGrantStreamEvent()
}

func (*ServiceGrantEvent) isServiceGrantStreamEvent() {}
func (*UnknownEvent) isServiceGrantStreamEvent()      {}

func decodeServiceGrantStreamEvent(data []byte) (ServiceGrantStreamEvent, error) {
	kind, err := eventField(data, "type")
	if err != nil {
		return nil, err
	}
	switch kind {
	case "service_grant":
		return decodeEvent[ServiceGrantEvent](data)
	case "error":
		return nil, eventError(data)
	}
	return unknownEvent(kind, data), nil
}

type SpriteChangefeedEvent interface {
	isSpriteChangefeedEvent()
}

func (*ChangefeedEvent) isSpriteChangefeedEvent() {}
func (*UnknownEvent) isSpriteChangefeedEvent()    {}

func decodeSpriteChangefeedEvent(data []byte) (SpriteChangefeedEvent, error) {
	kind, err := eventField(data, "type")
	if err != nil {
		return nil, err
	}
	switch kind {
	case "changefeed_status", "sprite", "sprite_deleted", "automations", "heartbeat":
		return decodeEvent[ChangefeedEvent](data)
	case "error":
		return nil, eventError(data)
	}
	return unknownEvent(kind, data), nil
}

type SpriteCheckpointEvent interface {
	isSpriteCheckpointEvent()
}

func (*OperationProgressEvent) isSpriteCheckpointEvent()  {}
func (*SpriteStatusEvent) isSpriteCheckpointEvent()       {}
func (*CheckpointProgressEvent) isSpriteCheckpointEvent() {}
func (*UnknownEvent) isSpriteCheckpointEvent()            {}

func decodeSpriteCheckpointEvent(data []byte) (SpriteCheckpointEvent, error) {
	kind, err := eventField(data, "type")
	if err != nil {
		return nil, err
	}
	switch kind {
	case "image_status", "sprite_suspended":
		return decodeEvent[OperationProgressEvent](data)
	case "sprite_status":
		return decodeEvent[SpriteStatusEvent](data)
	case "info", "complete":
		return decodeEvent[CheckpointProgressEvent](data)
	case "error":
		return nil, eventError(data)
	}
	return unknownEvent(kind, data), nil
}

type SpriteEgressAuditEvent interface {
	isSpriteEgressAuditEvent()
}

func (*EgressEvent) isSpriteEgressAuditEvent()            {}
func (*EgressAuditStatusEvent) isSpriteEgressAuditEvent() {}
func (*UnknownEvent) isSpriteEgressAuditEvent()           {}

func decodeSpriteEgressAuditEvent(data []byte) (SpriteEgressAuditEvent, error) {
	kind, err := eventField(data, "type")
	if err != nil {
		return nil, err
	}
	switch kind {
	case "egress":
		return decodeEvent[EgressEvent](data)
	case "egress_audit_status":
		return decodeEvent[EgressAuditStatusEvent](data)
	case "error":
		return nil, eventError(data)
	}
	return unknownEvent(kind, data), nil
}

type SpriteExecEvent interface {
	isSpriteExecEvent()
}

func (*ExecStatusEvent) isSpriteExecEvent() {}
func (*ExecOutputEvent) isSpriteExecEvent() {}
func (*ExecResultEvent) isSpriteExecEvent() {}
func (*UnknownEvent) isSpriteExecEvent()    {}

func decodeSpriteExecEvent(data []byte) (SpriteExecEvent, error) {
	kind, err := eventField(data, "type")
	if err != nil {
		return nil, err
	}
	switch kind {
	case "exec_status":
		return decodeEvent[ExecStatusEvent](data)
	case "stdout", "stderr":
		return decodeEvent[ExecOutputEvent](data)
	case "exec":
		return decodeEvent[ExecResultEvent](data)
	case "error":
		return nil, eventError(data)
	}
	return unknownEvent(kind, data), nil
}

type SpriteForkEvent interface {
	isSpriteForkEvent()
}

func (*ForkEvent) isSpriteForkEvent()    {}
func (*UnknownEvent) isSpriteForkEvent() {}

func decodeSpriteForkEvent(data []byte) (SpriteForkEvent, error) {
	kind, err := eventField(data, "type")
	if err != nil {
		return nil, err
	}
	switch kind {
	case "fork":
		return decodeEvent[ForkEvent](data)
	case "error":
		return nil, eventError(data)
	}
	return unknownEvent(kind, data), nil
}

type SpriteLogEvent interface {
	isSpriteLogEvent()
}

func (*LogEvent) isSpriteLogEvent()        {}
func (*LogsStatusEvent) isSpriteLogEvent() {}
func (*UnknownEvent) isSpriteLogEvent()    {}

func decodeSpriteLogEvent(data []byte) (SpriteLogEvent, error) {
	kind, err := eventField(data, "type")
	if err != nil {
		return nil, err
	}
	switch kind {
	case "log":
		return decodeEvent[LogEvent](data)
	case "logs_status":
		return decodeEvent[LogsStatusEvent](data)
	case "error":
		return nil, eventError(data)
	}
	return unknownEvent(kind, data), nil
}

type SpriteRestoreEvent interface {
	isSpriteRestoreEvent()
}

func (*OperationProgressEvent) isSpriteRestoreEvent() {}
func (*SpriteStatusEvent) isSpriteRestoreEvent()      {}
func (*RestoreEvent) isSpriteRestoreEvent()           {}
func (*UnknownEvent) isSpriteRestoreEvent()           {}

func decodeSpriteRestoreEvent(data []byte) (SpriteRestoreEvent, error) {
	kind, err := eventField(data, "type")
	if err != nil {
		return nil, err
	}
	switch kind {
	case "image_status", "sprite_suspended":
		return decodeEvent[OperationProgressEvent](data)
	case "sprite_status":
		return decodeEvent[SpriteStatusEvent](data)
	case "restore":
		return decodeEvent[RestoreEvent](data)
	case "error":
		return nil, eventError(data)
	}
	return unknownEvent(kind, data), nil
}

type SpriteServiceControlEvent interface {
	isSpriteServiceControlEvent()
}

func (*ServiceControlEvent) isSpriteServiceControlEvent() {}
func (*UnknownEvent) isSpriteServiceControlEvent()        {}

func decodeSpriteServiceControlEvent(data []byte) (SpriteServiceControlEvent, error) {
	kind, err := eventField(data, "type")
	if err != nil {
		return nil, err
	}
	switch kind {
	case "service":
		return decodeEvent[ServiceControlEvent](data)
	case "error":
		return nil, eventError(data)
	}
	return unknownEvent(kind, data), nil
}

type SpriteServicesEvent interface {
	isSpriteServicesEvent()
}

func (*SpriteEvent) isSpriteServicesEvent()  {}
func (*UnknownEvent) isSpriteServicesEvent() {}

func decodeSpriteServicesEvent(data []byte) (SpriteServicesEvent, error) {
	kind, err := eventField(data, "type")
	if err != nil {
		return nil, err
	}
	switch kind {
	case "sprite":
		return decodeEvent[SpriteEvent](data)
	case "error":
		return nil, eventError(data)
	}
	return unknownEvent(kind, data), nil
}

type SpriteStartEvent interface {
	isSpriteStartEvent()
}

func (*SpriteStatusEvent) isSpriteStartEvent()      {}
func (*SpriteResumedEvent) isSpriteStartEvent()     {}
func (*VMEvent) isSpriteStartEvent()                {}
func (*OperationProgressEvent) isSpriteStartEvent() {}
func (*UnknownEvent) isSpriteStartEvent()           {}

func decodeSpriteStartEvent(data []byte) (SpriteStartEvent, error) {
	kind, err := eventField(data, "type")
	if err != nil {
		return nil, err
	}
	switch kind {
	case "sprite_status":
		return decodeEvent[SpriteStatusEvent](data)
	case "sprite_resumed":
		return decodeEvent[SpriteResumedEvent](data)
	case "vm":
		return decodeEvent[VMEvent](data)
	case "image_status", "sprite_suspended":
		return decodeEvent[OperationProgressEvent](data)
	case "error":
		return nil, eventError(data)
	}
	return unknownEvent(kind, data), nil
}

type SpriteStopEvent interface {
	isSpriteStopEvent()
}

func (*SpriteStatusEvent) isSpriteStopEvent()  {}
func (*SpriteStoppedEvent) isSpriteStopEvent() {}
func (*UnknownEvent) isSpriteStopEvent()       {}

func decodeSpriteStopEvent(data []byte) (SpriteStopEvent, error) {
	kind, err := eventField(data, "type")
	if err != nil {
		return nil, err
	}
	switch kind {
	case "sprite_status":
		return decodeEvent[SpriteStatusEvent](data)
	case "sprite_stopped":
		return decodeEvent[SpriteStoppedEvent](data)
	case "error":
		return nil, eventError(data)
	}
	return unknownEvent(kind, data), nil
}
