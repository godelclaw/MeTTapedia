"""Replay all witness audits together with the GSLT and v13 interfaces."""

import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from replay_paths import path_sources
from agreement.coupling.replay_neutral import neutral_sources
import replay


def sources():
    roots = sorted(p.stem for p in replay.HERE.glob("*Audit.lean"))
    modules = replay.order(roots)
    base = replay.PROJECT / replay.PREFIX.rstrip(".").replace(".", "/")
    expected = {replay.PREFIX + p.stem for p in base.glob("*.lean")}
    actual = {name for name in modules if name.startswith(replay.PREFIX)}
    if actual != expected:
        raise ValueError(f"Witness coverage mismatch {sorted(actual ^ expected)}")
    modules["AllAxioms"] = (replay.HERE / "AllAxioms.lean").read_text(encoding="utf-8")
    for bridge in (path_sources(), neutral_sources()):
        for name, body in bridge.items():
            if modules.setdefault(name, body) != body:
                raise ValueError(f"Different sources for {name}")
    project = sum(name.startswith("Mettapedia.") for name in modules)
    if project != 4270:
        raise ValueError(f"Expected 4270 local project modules, found {project}")
    modules["Coverage"] = (HERE / "Coverage.lean").read_text(encoding="utf-8")
    return roots + ["Coverage"], modules


if __name__ == "__main__":
    if "LEAN_PATH" not in os.environ:
        raise SystemExit("Run under lake env")
    audits, local = sources()
    with TemporaryDirectory() as out:
        replay.replay_modules(audits, Path(out), local)
