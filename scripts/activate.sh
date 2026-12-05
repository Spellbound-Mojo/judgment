#!/usr/bin/env bash
# Pixi's docs/reference environments have no Mojo dependency.
if [[ "${PIXI_ENVIRONMENT_NAME:-default}" == default ]]; then
    python "${PIXI_PROJECT_ROOT}/scripts/source_dependencies.py" || return $?
fi
