"""Exact controls for rank-three Gaussian Laurent circuits.

All coefficients use pairs of ordinary integers. No floating point arithmetic.
"""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import comb

zero = (0, 0)
one = (1, 0)
ii = (0, 1)


def rotate(a, k):
    x, y = a
    return ((x, y), (-y, x), (-x, -y), (y, -x))[k % 4]


def plus(a, b):
    return (a[0] + b[0], a[1] + b[1])


def times(a, b):
    x, y = a
    z, w = b
    return (x * z - y * w, x * w + y * z)


def sharp():
    # chakalov's eight rows in c5c16314fffc. Each tuple gives exponent and phase.
    u = (0, 0)
    rows = (
        (u, (-2, 0), (-3, 0), (0, 3)),
        (u, (-1, 1), (-3, 0), (-2, 1)),
        (u, (-1, 1), (-1, 2), (-1, 0)),
        (u, u, (1, 0), (0, 3)),
        (u, (0, 2), (-1, 2), (1, 2)),
        (u, (1, 1), (1, 0), (2, 1)),
        (u, (1, 1), (3, 2), (3, 0)),
        (u, (2, 2), (3, 2), (1, 2)),
    )
    coeff = ((zero, ii), ((-1, 0), zero, (-1, 0)), (zero, one), (ii, one))
    for row in rows:
        acc = defaultdict(lambda: zero)
        for (d, s), p in zip(row, coeff):
            for j, z in enumerate(p):
                acc[d + j] = plus(acc[d + j], rotate(z, s))
        assert not any(v != zero for v in acc.values())
    minors(rows)
    return ((one,), (one,), (one, (0, -1)), (one, zero, one))


def minors(rows):
    counts = Counter()
    for rs in combinations(rows, 3):
        for js in combinations(range(4), 3):
            det = defaultdict(lambda: zero)
            for perm in permutations(js):
                parity = sum(a > b for a, b in combinations(perm, 2))
                deg, phase = zip(*(r[j] for r, j in zip(rs, perm)))
                i = sum(deg)
                det[i] = plus(det[i], rotate(one, sum(phase) + 2 * parity))
            assert any(v != zero for v in det.values())
            counts[js] += 1
    assert len(counts) == 4 and min(counts.values()) == comb(8, 3)
    print("Nonzero 3 by 3 minors", sum(counts.values()))


def packed(c, limit):
    # For |d| <= limit, encode x^limit c(x)x^d in base 32. In sums of four
    # shifted coefficients every real and imaginary digit has magnitude <=8.
    # A nonzero least digit cannot be cancelled by higher powers of 32.
    assert all(max(map(abs, z)) <= 2 for z in c)
    v = zero
    for z in reversed(c):
        v = plus(times(v, (32, 0)), z)
    return {
        (d, p): rotate(times(v, (32 ** (limit + d), 0)), p)
        for d in range(-limit, limit + 1)
        for p in range(4)
    }


def solutions(c, limit):
    a, b, d, e = (packed(p, limit) for p in c)
    pairs = defaultdict(list)
    for (i, u), (j, v) in product(a.items(), b.items()):
        pairs[plus(u, v)].append((i, j))
    # Normalize coordinate four to 1.
    for k, w in d.items():
        key = rotate(plus(w, e[0, 0]), 2)
        for i, j in pairs.get(key, ()):
            yield (i, j, k)


def audit(c):
    height = max(map(len, c)) - 1
    assert len(c[3]) - 1 == height
    assert all(p[0][0] > 0 and p[0][1] >= 0 and p[-1] != zero for p in c)
    rows = list(solutions(c, 3 * height))
    stars = [set() for _ in range(3)]
    exceptional = {}
    for y in rows:
        if (0, 2) in y:
            for j, t in enumerate(y):
                if t == (0, 2):
                    stars[j].add(y)
            continue
        low = min(0, *(t[0] for t in y))
        witnessed = False
        for i, j in combinations(range(3), 2):
            a, p = y[i]
            b, q = y[j]
            if a == b == low and (p - q) % 4 == 2:
                assert exceptional.setdefault((i, j), y) == y
                witnessed = True
        assert witnessed
    if all(p != c[3] for p in c[:3]):
        assert max(map(len, stars)) <= 2 and len(rows) <= 8
    elif len(set(c[:3])) < 3:
        assert len(set(exceptional.values())) <= 2
    else:
        assert not stars[c[:3].index(c[3])]
    return len(rows), len(set(exceptional.values()))


def main():
    c = sharp()
    print("Normalized example", audit(c))
    cycle = tuple((one, rotate(one, p)) for p in range(4))
    assert audit(cycle) == (8, 3)
    arcs = []
    for row in solutions(cycle, 3):
        row = (*row, (0, 0))
        m = min(d for d, _ in row)
        assert all(d - m in (0, 1) for d, _ in row)
        arcs.append(tuple((d - m, s) for d, s in row))
    minors(arcs)
    constants = [one, (1, 1), (2, 0), (1, 2)]
    polys = [(a,) for a in constants] + [
        (a, rotate(one, p)) for a in constants for p in range(4)
    ]
    counts = Counter()
    for c in combinations(polys, 4):
        # Distinct normalized coefficients exclude disjoint two-term cancellations.
        # Hence no gap of more than the maximum polynomial degree between
        # consecutive row exponents. The normalized search interval is complete.
        counts[audit(c)] += 1
    print(
        "Distinct lists",
        sum(counts.values()),
        "by (points, missed)",
        sorted(counts.items()),
    )
    for c in (
        (polys[i], polys[j], polys[k], polys[k])
        for i, j, k in product(range(5), range(5), range(4, 8))
    ):
        audit(c)
    assert len(list(solutions([(one,)] * 4, 4))) > 8
    print(
        "100 repeated lists checked in the finite window, all equal control exceeds 8"
    )


if __name__ == "__main__":
    main()
