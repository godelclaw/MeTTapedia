"""Check the distinct audit exports in the proof index together in one Lean environment."""
import argparse
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from replay import verify


def declarations():
    index = (HERE / "README.md").read_text(encoding="utf-8")
    links = re.findall(r"\]\((\.\./(?:\.\./\w+Audit|[\w-]+/Bridge)\.lean)\)", index)
    imports = set()
    checks = []
    for link in links:
        path = (HERE / link).resolve()
        path.relative_to(ROOT)
        lines = path.read_text(encoding="utf-8").splitlines()
        for line in lines:
            if line.startswith("import "):
                imports.add(line)
            elif line.startswith("#print axioms "):
                checks.append(line)
    if len(links) != 43 or len(set(links)) != 43:
        raise ValueError("The index must refer to 36 core and seven interface audits")
    if len(checks) != 2681 or len(set(checks)) != 2681:
        raise ValueError("Expected 2681 distinct audited declarations")
    return sorted(imports), checks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--targets", action="store_true", help="print the modules to build")
    imports, checks = declarations()
    if parser.parse_args().targets:
        print(" ".join(line.removeprefix("import ") for line in imports))
        return
    body = "\n".join(imports + checks) + "\n"
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "CheckConstruction.lean"
        path.write_text(body, encoding="utf-8")
        run = subprocess.run(["lean", str(path)], text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT)
        if run.returncode:
            print(run.stdout, end="")
            run.check_returncode()
        n = verify(path.stem, body, run.stdout)
    print(f"Checked {n} distinct declarations together across {len(imports)} imports.")


if __name__ == "__main__":
    main()
