"""Recompile the audited modules in isolation, check axioms and replay the kernel.

Run under lake env in a project providing the pinned Mathlib. The project
may be the main workspace or an independent Mathlib-only project.
"""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1] / "lean/mettapedia"
PREFIX = "Mettapedia.Combinatorics.WitnessRigidity."
PRIOR = {
    "Mettapedia.Algebra.QuantaleWeakness",
    "Mettapedia.ProbabilityTheory.WitnessWeights",
    "Mettapedia.ProbabilityTheory.WitnessWeightsBounds",
    "Mettapedia.ProbabilityTheory.WitnessWeightsCounts",
    "Mettapedia.ProbabilityTheory.WitnessWeightsPrior",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def source(name):
    if name.startswith(PREFIX) or name in PRIOR:
        return PROJECT / (name.replace(".", "/") + ".lean")
    if name.endswith("Audit") and "." not in name:
        return HERE / (name + ".lean")
    raise ValueError(f"Unrecognized local import {name}")


def order(roots):
    modules = {}

    def visit(name):
        if name in modules:
            return
        body = source(name).read_text(encoding="utf-8")
        for dep in re.findall(r"^import\s+(\S+)", body, flags=re.MULTILINE):
            if not dep.startswith("Mathlib."):
                visit(dep)
        modules[name] = body

    for name in roots:
        visit(name)
    return modules


def verify(name, body, output):
    expected = len(re.findall(r"^#print axioms ", body, flags=re.MULTILINE))
    reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output)
    found = len(reports) + output.count("does not depend on any axioms")
    extra = {x.strip() for line in reports for x in line.split(",")} - ALLOWED
    if extra or found != expected:
        raise ValueError(f"{name}, expected {expected} reports, got {found}, extra axioms {extra}")
    return found


def replay(roots, out):
    modules = order(roots)
    if set(roots) == {p.stem for p in HERE.glob("*Audit.lean")}:
        base = PROJECT / PREFIX.rstrip(".").replace(".", "/")
        expected = {PREFIX + p.stem for p in base.glob("*.lean")}
        actual = {name for name in modules if name.startswith(PREFIX)}
        if actual != expected:
            raise ValueError(f"Audit coverage mismatch: {sorted(actual ^ expected)}")
        modules["AllAxioms"] = (HERE / "AllAxioms.lean").read_text(encoding="utf-8")
    replay_modules(roots, out, modules)


def replay_modules(roots, out, modules):
    """Rebuild an ordered mapping of local sources in an isolated project."""
    paths = [str(out)] + [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep)
                          if p and not (Path(p) / "Mettapedia").is_dir()]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths))
    shutil.copyfile(PROJECT / "lean-toolchain", out / "lean-toolchain")
    modules = dict(modules)
    modules["CheckedWitnessResults"] = "".join(f"import {root}\n" for root in roots)
    checks = 0
    for name, body in modules.items():
        path = Path(name.replace(".", "/") + ".lean")
        (out / path.parent).mkdir(parents=True, exist_ok=True)
        (out / path).write_text(body, encoding="utf-8")
        print("Checking", name, flush=True)
        run = subprocess.run(["lean", "-o", str(path.with_suffix(".olean")), str(path)],
                             cwd=out, env=env, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, text=True)
        if run.stdout:
            print(run.stdout, end="", flush=True)
        run.check_returncode()
        checks += verify(name, body, run.stdout)
    print(f"Checked {checks} exported results. Replaying all dependencies.", flush=True)
    subprocess.run(["leanchecker", "--fresh", "--verbose", "CheckedWitnessResults"],
                   cwd=out, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("audits", nargs="*", help="audit modules without .lean, default all")
    roots = parser.parse_args().audits or sorted(p.stem for p in HERE.glob("*Audit.lean"))
    available = {p.stem for p in HERE.glob("*Audit.lean")}
    if not roots or set(roots) - available:
        parser.error(f"Choose from {sorted(available)}")
    if "LEAN_PATH" not in os.environ:
        parser.error("Run with lake env python3 -B replay.py")
    with TemporaryDirectory() as tmp:
        replay(roots, Path(tmp))


if __name__ == "__main__":
    main()
