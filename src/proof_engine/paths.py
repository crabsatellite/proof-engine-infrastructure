from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Any

from .errors import ValidationError
from .io import load_json, resolve_inside


@dataclass(frozen=True)
class ProjectPaths:
    root: Path
    engine_dir: Path
    config_path: Path
    config: dict[str, Any]

    @classmethod
    def discover(cls, explicit: str | Path | None = None) -> "ProjectPaths":
        start = Path(explicit).resolve() if explicit else Path.cwd().resolve()
        candidates = [start, *start.parents]
        for root in candidates:
            config_path = root / ".proof-engine" / "config.json"
            if config_path.is_file():
                config = load_json(config_path)
                if not isinstance(config, dict):
                    raise ValidationError(f"config must be a JSON object: {config_path}")
                return cls(root, config_path.parent, config_path, config)
        raise ValidationError(
            f"no .proof-engine/config.json found from {start}; run the importer first"
        )

    def data_path(self, key: str) -> Path:
        paths = self.config.get("paths")
        if not isinstance(paths, dict) or key not in paths:
            raise ValidationError(f"config paths.{key} is missing")
        return resolve_inside(self.engine_dir, paths[key])

    @property
    def graph(self) -> Path:
        return self.data_path("graph")

    @property
    def references(self) -> Path:
        return self.data_path("references")

    @property
    def definitions(self) -> Path:
        paths = self.config.get("paths")
        if isinstance(paths, dict) and "definitions" in paths:
            return resolve_inside(self.engine_dir, paths["definitions"])
        # Runtime upgrades add this project-owned registry without rewriting
        # historical configs.  New projects name it explicitly.
        return self.engine_dir / "data" / "definitions.json"

    @property
    def checks(self) -> Path:
        return self.data_path("checks")

    @property
    def bindings(self) -> Path:
        return self.data_path("bindings")

    @property
    def strengths(self) -> Path:
        return self.data_path("strengths")

    @property
    def scopes(self) -> Path:
        return self.data_path("scopes")

    @property
    def resources(self) -> Path:
        return self.data_path("resources")

    @property
    def routes(self) -> Path:
        return self.data_path("routes")

    @property
    def research_base(self) -> Path | None:
        paths = self.config.get("paths")
        if not isinstance(paths, dict) or "research_base" not in paths:
            return None
        return resolve_inside(self.engine_dir, paths["research_base"])

    @property
    def build(self) -> Path:
        return self.data_path("build")

    @property
    def generated_dir(self) -> Path:
        return self.data_path("generated_dir")

    @property
    def transitions_dir(self) -> Path:
        return self.data_path("transitions_dir")

    @property
    def workspaces_dir(self) -> Path:
        return self.data_path("workspaces_dir")

    @property
    def lock(self) -> Path:
        return self.engine_dir / "registry.lock.json"

    @property
    def install_record(self) -> Path:
        return self.engine_dir / "install.json"
