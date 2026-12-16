"""Print the support-gap proof as a standalone Lean file with Mathlib imports."""
from pathlib import Path
import sys


def export():
    here = Path(__file__).resolve().parent
    theory = here.parents[1] / "lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity"
    modules = ["Marginals", "Residual", "Degree", "Ternary"]
    sources = [theory / f"{m}.lean" for m in modules] + [here / "GapStatement.lean"]
    imports, bodies = [], []
    available = set()
    for path in sources:
        lines = path.read_text(encoding="utf-8").splitlines()
        while lines and lines[0].startswith("import "):
            name = lines.pop(0).split()[1]
            if name.startswith("Mathlib."):
                if name not in imports:
                    imports.append(name)
            elif name not in available:
                raise ValueError(f"unresolved dependency {name} in {path.name}")
        available.add("Mettapedia.Combinatorics.WitnessRigidity." + path.stem)
        bodies.append("\n".join(lines).strip())
    header = "\n".join(f"import {name}" for name in imports)
    return "\n\n".join([header] + bodies) + "\n"


if __name__ == "__main__":
    sys.stdout.buffer.write(export().encode("utf-8"))
