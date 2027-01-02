"""TOML configuration loader."""

from __future__ import annotations

import tomllib
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class LeanConfig:
    local_project: str = "."
    default_timeout: float = 60.0


def load_config(path: str | Path | None = None) -> LeanConfig:
    """Load configuration from a TOML file.

    Falls back to defaults if no path is provided or file doesn't exist.
    """
    if path is None:
        for candidate in ["mathfinlib.toml", "pyproject.toml"]:
            p = Path(candidate)
            if p.exists():
                path = p
                break

    if path is None or not Path(path).exists():
        return LeanConfig()

    with open(path, "rb") as f:
        raw = tomllib.load(f)

    tool = raw.get("tool", {})
    if not isinstance(tool, dict):
        raise ValueError("Expected a tool configuration table")
    data = tool.get("mathfinlib", raw.get("mathfinlib", raw))
    if not isinstance(data, dict):
        raise ValueError("Expected a mathfinlib configuration table")
    if "orchestrator" in data:
        raise ValueError("Move orchestrator.default_timeout to lean.default_timeout")
    lean = data.get("lean", {})
    if not isinstance(lean, dict):
        raise ValueError("Expected a Lean configuration table")
    return LeanConfig(
        local_project=lean.get("local_project", LeanConfig.local_project),
        default_timeout=lean.get("default_timeout", LeanConfig.default_timeout),
    )
