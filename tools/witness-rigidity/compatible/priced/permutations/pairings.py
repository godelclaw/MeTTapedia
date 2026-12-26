"""Pairing census with independent orbit and rank checks."""

import argparse
from collections import Counter
from math import factorial, prod
from pathlib import Path
import subprocess
import tempfile

from check_width import project
from layers import ALL, EVEN, GROUP, ODD, det, templates, transform

HERE = Path(__file__).resolve().parent


def cycles(perm):
    rest = set(range(len(perm)))
    lengths = Counter()
    while rest:
        k = min(rest)
        n = 0
        while k in rest:
            rest.remove(k)
            n += 1
            k = perm[k]
        lengths[n] += 1
    return lengths


def roots(k, n):
    # A cycle survives alone only when its length k is odd. Pairing it
    # with a second k-cycle gives k ways to interleave their entries.
    if n == 0:
        return 1
    singles = roots(k, n - 1) if k % 2 else 0
    return singles + ((n - 1) * k * roots(k, n - 2) if n >= 2 else 0)


def fixed(flip, p, q):
    if flip:
        square = cycles([q[i] for i in p])
        return prod(roots(k, n) for k, n in square.items())
    t = cycles(p)
    return 0 if t != cycles(q) else prod(k**n * factorial(n) for k, n in t.items())


def symmetry(even, odd):
    total = 0
    rows = []
    for g in GROUP:
        u = [transform(m, g) for m in even]
        v = [transform(m, g) for m in odd]
        flip = u[0] in odd
        p = [(odd if flip else even).index(x) for x in u]
        q = [(even if flip else odd).index(x) for x in v]
        assert sorted(p) == sorted(q) == list(range(12))
        total += fixed(flip, p, q)
        rows.append([int(flip), *p, *q])
    assert len(rows) == len({tuple(r) for r in rows}) == 1152
    assert total % len(rows) == 0
    return total // len(rows), rows


def run(program, full):
    even, odd = (EVEN[::-1], ODD[::-1]) if full else (EVEN, ODD)
    count, actions = symmetry(even, odd)
    directions = {}
    for m in range(ALL + 1):
        if m.bit_count() > 6:
            continue
        coords = project([(m >> k) & 1 for k in range(16)])
        if coords:
            directions.setdefault(m if full else coords, m)
    signs = [s for s in templates() if abs(det(s)) == 8]
    assert len(signs) == 168
    data = [
        [int(full), len(directions)],
        *zip(even, odd),
        *actions,
        signs,
        directions.values(),
    ]
    text = "\n".join(" ".join(map(str, row)) for row in data)
    log = subprocess.run(
        [program], input=text, text=True, capture_output=True, check=True
    )
    table = [tuple(map(int, line.split())) for line in log.stdout.splitlines()]
    assert sum(row[3] for row in table) == count
    assert sum(row[4] for row in table) == factorial(12)
    return table


def main():
    if not __debug__:
        raise SystemExit("Enable assertions for the checks")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="also scan every pairing")
    options = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        program = Path(work) / "pairings"
        subprocess.run(
            [
                "c++",
                "-std=c++20",
                "-O3",
                "-Wall",
                "-Wextra",
                HERE / "pairings.cpp",
                "-o",
                program,
            ],
            check=True,
        )
        a = run(program, False)
        print("dimension binary_rank rectangle_test orbits pairings")
        for r in a:
            print(*r)
        for label, predicate in [
            ("all", lambda d, e, r: True),
            ("weight up to six", lambda d, e, r: e > 0),
            ("two directions", lambda d, e, r: e >= 2),
            ("rectangle test", lambda d, e, r: r),
        ]:
            selected = [x for x in a if predicate(*x[:3])]
            print(
                label,
                sum(x[3] for x in selected),
                sum(x[4] for x in selected),
                flush=True,
            )
        if options.full:
            assert run(program, True) == a
            print("Full and rooted counts agree")


if __name__ == "__main__":
    main()
