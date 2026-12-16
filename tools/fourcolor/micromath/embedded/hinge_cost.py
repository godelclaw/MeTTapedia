"""Minimum number of equal turns in each prescribed geometric packing.

Check negative results by replaying unit propagation. Check positive results
by reconstructing all vertex colours and testing every paired edge.
"""

import json
import subprocess
import sys
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from paired import check, geometry, reconstruct


def replay(clauses, path):
    """Check the RUP subset of text LRAT. Ignore deletions and reject RAT steps."""
    known = dict(enumerate(clauses, 1))
    with path.open() as proof:
        for line in proof:
            parts = line.split()
            if parts[1] == "d":
                continue
            key, *payload = map(int, parts)
            stop = payload.index(0)
            claim = payload[:stop]
            hints = payload[stop + 1 : -1]
            check(key > 0 and key not in known and payload[-1] == 0 and hints)
            false = set(claim)
            for ref in hints:
                check(ref > 0)
                unset = [v for v in known[ref] if v not in false]
                if not unset:
                    break
                check(len(unset) == 1 and -unset[0] not in false)
                false.add(-unset[0])
            else:
                raise ValueError("missing unit conflict")
            if not claim:
                return
            known[key] = claim
    raise ValueError("no contradiction")


def solve(rows, faces, pairs, bound, solver):
    count = len(faces)
    clauses = [[1]]  # reversal fixes the first sign
    for v, row in enumerate(rows):
        star = [i + 1 for i, f in enumerate(faces) if v in f]
        check(len(star) == len(row))
        for bits in product((0, 1), repeat=len(star)):
            if (len(star) - 2 * sum(bits)) % 3:
                clauses.append(
                    [-x if b else x for x, b in zip(star, bits, strict=True)]
                )
    # Unary prefix counter. Forward clauses suffice for the upper limit.
    prev = []
    for i, j in pairs:
        eq = count + 1
        clauses.extend([[i + 1, j + 1, eq], [-i - 1, -j - 1, eq]])
        now = list(range(eq + 1, eq + bound + 2))
        count = now[-1]
        clauses.extend([[-eq, now[0]], [-now[-1]]])
        for t, old in enumerate(prev[:-1]):
            clauses.extend([[-old, now[t]], [-old, -eq, now[t + 1]]])
        prev = now
    cnf = f"p cnf {count} {len(clauses)}\n" + "".join(
        " ".join(map(str, row)) + " 0\n" for row in clauses
    )
    with TemporaryDirectory() as work:
        source = Path(work) / "input.cnf"
        proof = Path(work) / "proof.lrat"
        source.write_text(cnf)
        proc = subprocess.run(
            [solver, "-q", "--lrat", "--no-binary", source, proof],
            text=True,
            capture_output=True,
            check=False,
        )
        if proc.returncode == 20:
            check("s UNSATISFIABLE" in proc.stdout)
            replay(clauses, proof)
            return None
    check(proc.returncode == 10 and "s SATISFIABLE" in proc.stdout)
    pos = {
        int(x)
        for line in proc.stdout.splitlines()
        if line.startswith("v ")
        for x in line.split()[1:]
        if int(x) > 0
    }
    return tuple(i + 1 in pos for i in range(len(faces)))


def measure(data, solver):
    rows = data["rows"]
    faces, edges, _ = geometry(rows)
    pairs = [edges[tuple(e)] for e in data["chosen"]]
    check(len({i for pair in pairs for i in pair}) == 2 * len(pairs))
    lo, hi = -1, len(pairs) + 1
    while hi - lo > 1:
        target = (lo + hi) // 2
        bits = solve(rows, faces, pairs, target, solver)
        if bits is None:
            lo = target
        else:
            field = {"rows": rows, "pairs": [], "minus": [], "plus": []}
            for f, b in zip(faces, bits, strict=True):
                field["plus" if b else "minus"].append(f)
            colours = reconstruct(field)
            hi = sum(bits[i] == bits[j] for i, j in pairs)
            check(lo < hi <= target)
            for i, j in pairs:
                x, y = set(faces[i]) ^ set(faces[j])
                check((colours[x] != colours[y]) == (bits[i] == bits[j]))
            witness = colours
        print("interval", lo + 1, hi, flush=True)
    check(hi <= len(pairs))
    return hi, witness


if __name__ == "__main__":
    fixtures = json.loads(Path(__file__).with_name("hinge_packings.json").read_text())
    for name, data in fixtures.items():
        print(name, len(data["chosen"]), flush=True)
        print(name, *measure(data, sys.argv[1]), flush=True)
