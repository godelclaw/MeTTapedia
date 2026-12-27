"""Recompile the neutrality bridge with all its local Lean sources and replay the kernel."""

import os
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from replay import PROJECT, replay_modules


def neutral_sources():
    modules = {}

    def visit(name):
        if name in modules:
            return
        if name == "NeutralityBridge":
            file = HERE / "Bridge.lean"
        elif name.startswith("Mettapedia."):
            file = PROJECT / (name.replace(".", "/") + ".lean")
            file.resolve().relative_to(PROJECT)
        else:
            return
        body = file.read_text(encoding="utf-8")
        for dep in re.findall(r"^(?:(?:public|meta) )*import\s+(\S+)", body, flags=re.MULTILINE):
            visit(dep)
        modules[name] = body

    visit("NeutralityBridge")
    return modules


if __name__ == "__main__":
    if "LEAN_PATH" not in os.environ:
        raise SystemExit("Run under lake env")
    with TemporaryDirectory() as tmp:
        replay_modules(["NeutralityBridge"], Path(tmp), neutral_sources())
