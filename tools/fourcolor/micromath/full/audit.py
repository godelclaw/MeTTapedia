#!/usr/bin/env python3
"""Find named equations in a Micromath prefix and check their use at the root.

The C checkers validate the proof. This separate audit tracks source names
only by exact equations and locations, ignoring all proof annotations.
"""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile


NAMES = (
    "color-cases", "color-trace-list", "color-xor-cancel", "color-xor-commutative",
    "matching-carrier", "matching-empty", "matching-selection-edges",
    "matching-single-chord", "matching-transport", "trace-active-list",
    "trace-active-views", "trace-space-shape",
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def dump(path):
    with path.open("rb") as f:
        def word():
            return struct.unpack("<Q", f.read(8))[0]
        require(f.read(8) == b"MiMATH\x00\x04", "challenge header")
        last = word()
        rows = [struct.unpack("<4Q", f.read(32)) for _ in range(word())]
        truth, _, goal = word(), word(), word()
        return last, rows, truth, goal


def prefix(host, proof, count):
    """Read the equations of the first count proof instructions."""
    _, rows, truth, _ = dump(host)
    symbols, proved = {}, {}
    slots = dict(enumerate(rows))
    for out, fun, x, y in rows:
        symbols.setdefault((fun, x, y), out)
    with proof.open("rb") as f:
        def operand():
            n = 0
            for shift in range(0, 35, 7):
                b = f.read(1)[0]
                n |= (b & 127) << shift
                if b < 128:
                    return n
            raise ValueError("oversized operand")

        require(f.read(8) == b"MiPROOF\x01", "proof header")
        for i in range(1, count + 1):
            op = f.read(1)[0]
            if op == 1:
                operand()
                continue
            if op == 2:
                eq = tuple(operand() for _ in range(4))
            elif op in (3, 4):
                x, y = operand(), operand()
                eq = (x if op == 3 else y, op - 3, x, y)
            elif op == 5:
                x = operand()
                eq = (x, x, 0, 1)
            else:
                require(op in (6, 7), "invalid substitution")
                m, x, y, t = (slots[operand()] for _ in range(4))
                require(m[2:] == (x[1], y[1]) and x[2:] == y[2:], "different contexts")
                if op == 6:
                    require(t[1:] == (m[0], *x[2:]), "SUB1")
                    eq = (t[0], m[1], x[0], y[0])
                else:
                    require(t[1:] == (m[1], x[0], y[0]), "SUB2")
                    eq = (t[0], m[0], x[2], x[3])
            slots[operand()] = eq
            symbols.setdefault(eq[1:], eq[0])
            if eq[0] == truth and eq[2:] == (0, 1):
                proved.setdefault(eq[1], []).append(i)
    return rows, truth, symbols, proved


def locate(path, host_rows, host_true, symbols, proved):
    """Demand a witness for every definition of a stock finitary formula."""
    last, rows, truth, goal = dump(path)
    require(rows[:134] == host_rows[:134] and truth == host_true, "base mismatch")
    # The 134 common statements end at symbol 106. All remaining rows of
    # these particular challenges are plain definitions, in symbol order.
    renaming = list(range(107))
    for out, fun, x, y in rows[134:]:
        require(out == len(renaming) and max(fun, x, y) < out, "unexpected assumption")
        key = renaming[fun], renaming[x], renaming[y]
        if key not in symbols:
            return []
        renaming.append(symbols[key])
    require(last + 1 == len(renaming) and goal <= last, "incomplete name mapping")
    return proved.get(renaming[goal], [])


def run(*cmd, **kwargs):
    return subprocess.check_output(cmd, text=True, **kwargs).strip()


def audit(um, host, proof, retained, scanner, work):
    data = prefix(host, proof, retained)
    base = work / "finitary.umd"
    run(um / "build-axioms", "--fragment", "finitary", base)
    ids = {}
    for name in NAMES:
        st = work / (name + ".umd")
        run(um / "definitions/build-four-color-finitary-challenge", name, base, st)
        matches = locate(st, *data)
        if matches:
            ids[name] = matches
    indices = sorted({i for group in ids.values() for i in group})
    if not indices:
        return {}
    with proof.open("rb") as f:
        rows = run(scanner, *map(str, indices), stdin=f).splitlines()
    require(len(rows) == len(indices), "missing dependency observations")
    reached = {int(row.split()[0]) for row in rows if row.endswith(" reaches")}
    return {name: [i for i in group if i in reached] for name, group in ids.items()
            if any(i in reached for i in group)}


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(4 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("um", type=Path, help="stock Micromath checkout with checkers built")
    parser.add_argument("proof", type=Path, help="raw composed UMP")
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    receipt = json.loads((here / "receipt.json").read_text())
    um, proof = args.um.resolve(), args.proof.resolve()
    require(run("git", "-C", um, "rev-parse", "HEAD") == receipt["micromath"], "revision")
    run("git", "-C", um, "diff", "--exit-code", "HEAD", "--")
    require(digest(proof) == receipt["proof"]["sha256"], "proof digest")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        host = work / "challenge.umd"
        base = work / "axioms.umd"
        run(um / "build-axioms", "--universes", "1", base)
        run(um / "definitions/four-color/build-challenge", "four-color", base, host)
        require(digest(host) == receipt["challenge_sha256"], "challenge digest")
        native = run(um / "check-solution", host, proof)
        with proof.open("rb") as f:
            independent = run(um / "build/four-color/independent-check", cwd=work, stdin=f)
        require(native == independent == "challenge proven", "failed checker verdict")
        print("Both checkers proved the full challenge.", flush=True)
        scanner = work / "reaches"
        run("c++", "-std=c++17", "-O3", here / "reaches.cpp", "-o", scanner)
        used = audit(um, host, proof, receipt["module"]["module_rows_retained"], scanner, work)
        require(used == receipt["premises"], "different dependencies")
        print(json.dumps(used, indent=2))


if __name__ == "__main__":
    main()
