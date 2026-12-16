"""Shared-lift checks for consecutive SU(2) plaquette stars.

Run python3 averaged_shared.py --output averaged_shared_results.json
next to averaged_six.py and averaged_six_angles.txt. The integer trials
bound the fine costs. The noncommuting square and path products use
exact rational quaternions. No minimization or sampling is needed.
"""

import argparse
import json
import math
from fractions import Fraction as Q
from pathlib import Path

from averaged_six import (
    BITS,
    MIDDLE,
    ORIGIN,
    SCALE,
    SITES,
    SQUARES,
    path,
    phase,
    square,
    trig,
)

if not __debug__:
    raise RuntimeError("Enable assertions to run the certificates.")

ONE = (1, 0, 0, 0)
NEG = (-1, 0, 0, 0)
ROOTS = [ORIGIN, (1, 0, 0, 2), (1, 0, 2, 0)]


def shift(e, v, k=1):
    x, j = e
    return tuple(a + k * b for a, b in zip(x, v)), j


def mul(q, r):
    a, b, c, d = q
    x, y, z, w = r
    return (
        a * x - b * y - c * z - d * w,
        a * y + b * x + c * w - d * z,
        a * z - b * w + c * x + d * y,
        a * w + b * z - c * y + d * x,
    )


def rot(i, n, sign=1):
    u = [Q(n * n - 1, n * n + 1), 0, 0, 0]
    u[i] = Q(2 * n, n * n + 1)
    assert sum(x * x for x in u) == 1
    return tuple(sign * x for x in u)


def evaluate(U, word):
    p = ONE
    for e, sgn in word:
        a, b, c, d = U.get(e, ONE)
        p = mul(p, (a, sgn * b, sgn * c, sgn * d))
    return p


def check_cost(moves):
    """Add one negative copy of the axis-one trial at each additional root."""
    rows = [
        list(map(int, s.split()))
        for s in Path(__file__)
        .with_name("averaged_six_angles.txt")
        .read_text()
        .splitlines()
    ]
    assert len(rows) == len(SITES) and all(len(row) == 12 for row in rows)
    f = {}
    for v in moves:
        for x, row in zip(SITES, rows):
            for i in range(4):
                e = shift((x, i), v, 2)
                f[e] = f.get(e, 0) + (1 if v == ORIGIN else -1) * row[i]
    flip = {(v, 1) for v in moves}
    # These are unions of translates of the complete single-trial lists.
    faces = {shift(p, v, 2) for v in moves for p in SQUARES}
    middle = {shift(e, v) for v in moves for e in MIDDLE}
    fine = sum(SCALE - trig(phase(f, square(p)))[0] for p in faces)
    kernel = 0
    for e in middle:
        a, b, c, d = map(sum, zip(*(trig(phase(f, path(e, z))) for z in BITS)))
        kernel += (
            math.isqrt(max(a * a, b * b) + max(c * c, d * d))
            + 1
            + (b if e in flip else -a)
        )
    return Q(4 * fine + kernel, 4 * SCALE)


def inspect(n):
    v = ROOTS[:n]
    upper = check_cost(v)
    assert upper < Q(["6.981586", "13.959855", "20.937250"][n - 1])
    signs = {(x, 1): NEG for x in v}
    tags = {p for x in v for p in SQUARES if (x, 1) in dict(square(p))}
    assert len(tags) == 6 * n and all(evaluate(signs, square(p)) == NEG for p in tags)

    def total(V, e):
        return tuple(map(sum, zip(*(evaluate(V, path(e, b)) for b in BITS))))

    # Vertices of a translated path range from 2x to 2x+3. This box
    # covers every possible path through any of the changed links.
    outgoing = MIDDLE
    assert all(-2 <= (a - 3) // 2 and a // 2 <= 1 for x, _ in signs for a in x)
    nums = {e: total(signs, e)[0] for e in outgoing}
    zeros = sorted(e for e, u in nums.items() if not u)
    assert min(nums.values()) >= 0
    assert zeros == sorted((ORIGIN, j) for j in [3, 2][: n - 1])
    assert nums[ORIGIN, 3] == (8 if n == 1 else 0)
    out = {
        "upper": str(upper),
        "affected_faces": len(tags),
        "center_numerator": nums[ORIGIN, 3],
        "free": zeros,
    }
    if n == 3:
        # Add two adjacent stars with distinct color axes. Perturbing
        # their middle links costs at most four times the chord apiece.
        u = signs.copy()
        p = (-1, 0, 0, 0)
        u[p, 1] = rot(1, 20000)
        u[p, 2] = rot(2, 20000)
        A = {j for j in SQUARES if u.keys() & dict(square(j)).keys()}
        assert len(A) == 28 and tags <= A
        for j in A:
            hol = evaluate(u, square(j))
            if j in tags:
                assert 1 + hol[0] < Q(1, 10**7)
            else:
                assert 1 - hol[0] < Q(1, 10**7)
        a, b = [evaluate(u, square((p, (i, 3)))) for i in [1, 2]]
        assert mul(a, b) != mul(b, a)
        for e in zeros:
            assert total(u, e) == (0, 0, 0, 0)
        # All other links on the positive outgoing test squares
        # minimize at one, even with these two perturbations.
        W = {(ORIGIN, 2): rot(1, 100, -1), (ORIGIN, 3): rot(2, 100, -1)}
        for dirs in [(0, 2), (0, 3), (2, 3)]:
            for e, _ in square((ORIGIN, dirs)):
                if e not in W:
                    x, y, z, t = total(u, e)
                    assert x > 0 and y == z == t == 0
        g, h = [evaluate(W, square((ORIGIN, (0, j)))) for j in [2, 3]]
        assert mul(g, h) != mul(h, g)
        assert 1 - h[0] > Q("1.99")
        assert upper + Q(".0008") < 18 * Q("1.1725") - Q(".000001")
        out["marked_with_neighbors"] = len(A)
        out["coarse_y"] = str(1 - h[0])
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    dst = parser.parse_args().output
    result = [inspect(n) for n in [1, 2, 3]]
    if dst:
        dst.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("All shared-lift checks passed.")
