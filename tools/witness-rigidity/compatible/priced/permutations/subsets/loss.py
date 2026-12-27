"""Generate minors of the leading relations in characteristic three."""

from blocks import CASES, choose, parse, pivots, determinant
from subsets import paired, rank
from math import comb
from random import Random
from minors import inverse, pack
import json


def idl(t, h):
    pattern, rank, _ = CASES[t][h - 1]
    rows = parse(pattern)
    k = t - h
    pairs = [(u, i) for u in choose(range(2 * t), k - 1) for i in range(h)]
    sets = list(choose(range(2 * t), k))
    m = [
        [
            sum(rows[i][j] for j in set(s) - set(u)) if set(u) <= set(s) else 0
            for s in sets
        ]
        for u, i in pairs
    ]
    a, b = pivots(m)
    assert len(a) == len(b) == len(sets) - rank
    return (
        [sets[j] for j in b],
        [pairs[i] for i in a],
        [[m[i][j] for i in a] for j in b],
    )


def record(t, h):
    s, pairs, m = idl(t, h)
    k, c = inverse(m)
    return dict(
        s=pack(s, 2 * t),
        u=pack((pair[0] for pair in pairs), 2 * t),
        use=pack(([pair[1]] for pair in pairs), h),
        r=len(s),
        k=k,
        determinant=determinant(m),
        c=pack(c, 512, 256),
        b=pack(m, 512, 256),
    )


def controls():
    rng = Random(138)
    expected = [None, [2, 1], [6, 3, 1], [20, 9, 4, 1], [70, 29, 13, 5, 1]]
    sites = []
    for t in range(1, 5):
        a = expected[t]

        def total(d):
            return sum(comb(d, h) * x for h, x in enumerate(a))

        for d in range(301):
            n = d + 2 * t
            x = total(d) ** 24 * 70**n
            y = a[0] ** 24 * 6714**n
            assert x <= y
            if x == y:
                sites.append((t, n))
        # Cross-check actual ranks on arrays without an identity submatrix requirement.
        for d in (1, 2, 3):
            n = 2 * t + d
            top = total(d)
            full = [[1] * n for _ in range(d)]
            assert rank(paired(n, t, b=full), 3) <= top
            if d == 1 and t >= 2:
                assert rank(paired(n, t, b=full), 3) == top
            if d == 3:
                assert rank(paired(n, t, b=full), 3) == 0
            for _ in range(4):
                b = [[rng.randrange(3) for _ in range(n)] for _ in range(d)]
                assert rank(paired(n, t, b=b), 3) <= top
    assert sites == [(4, 24)]
    # The upper bound genuinely depends on the characteristic.
    assert rank(paired(5, 2, b=[[1] * 5]), 5) > 9


if __name__ == "__main__":
    controls()
    print(
        json.dumps(
            {str(t) + str(h): record(t, h) for t in CASES for h in range(1, t)},
            indent=2,
        )
    )
