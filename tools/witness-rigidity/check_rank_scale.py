"""Independent linear algebra for the dimension bound approaching twice minimum."""
from collections import Counter
from itertools import combinations
from random import Random

from check_filtration import orbits, rank, signed_four


def box(n):
    return [(1,)+tuple(x >> i & 1 for i in range(n)) for x in range(1 << n)]


def half_rank():
    pts = range(16)
    checks = Counter()
    for j in range(1, 5):
        tests = [t for t in pts if t.bit_count() < j-1]
        for w in range(1, (1 << j)+1):
            for support in combinations(pts, w):
                r = w-rank(tuple(int(x & t == t) for x in support) for t in tests)
                assert r <= j+1
                checks["subsets"] += 1
                if r == j+1 and r >= 4:
                    checks["maximal"] += 1
                    for i in range(4):
                        s = sum((x >> i) & 1 for x in support)
                        assert s in (0, 1 << (j-1), w)
    print("Joint support", dict(checks), flush=True)


def profile(n, table, stats):
    # All positive-face functionals evaluated on weighted coordinate columns.
    rows = box(n)
    size = 1 << n
    a = rank(rows[x] for x in table)
    tests = [tuple(q*table.get(x, 0) % 3 for q in rows[x]) for x in range(size)]
    for i in range(n):
        for x in range(size):
            if not (x >> i & 1):
                tests[x] = tuple((u+v) % 3 for u, v in zip(tests[x], tests[x | 1 << i]))
    # tests[s] sums over supersets of s after the transform.
    order = min(s.bit_count() for s in range(size) if tests[s][0])
    for y in range(size):
        if y.bit_count() != order or not tests[y][0]:
            continue
        stats["pivots"] += 1
        # The moment tests on subsets of y express centering.
        basis = [tests[t] for t in range(size) if t & ~y == 0]
        for j in range(n+3):
            selected = basis+[row for t, row in enumerate(tests) if t.bit_count() < order+j-1]
            r = a-rank(selected)
            if j == 0:
                assert a == r+order+1
            if r == 0:
                break
            charge, scale = (1, 4) if r == 1 else ((1 << r)-2, 1 << r)
            lhs = (len(table)-(1 << order))*scale
            rhs = charge << (order+j)
            assert lhs >= rhs, (n, table, y, j, r)
            stats["positive levels"] += 1
            stats["tight levels"] += lhs == rhs
            stats["largest rank"] = max(stats["largest rank"], r)
            stats["deepest"] = max(stats["deepest"], j)


def exchanges():
    # Build the supports directly as two punctured faces. Include pinned
    # bits and independent free bits in addition to the switched sites.
    for r in range(2, 13):
        for pad in range(3):
            side = 1 << r
            points = []
            for t in range(1 << pad):
                for x in range(1, side):
                    points.extend(((x, 0, t), (0, x, t)))
            codes = [x+(y << r)+(t << (2*r))+(1 << (2*r+pad)) for x, y, t in points]
            a = rank(tuple(z >> i & 1 for i in range(2*r+pad+1))+(1,) for z in codes)
            m = r+pad
            assert a-m-1 == r
            assert ((1 << (m+1))-len(points))*(1 << r) == 1 << (m+1)
    print("All 33 exchange shapes tight through rank 12")


if __name__ == "__main__":
    half_rank()
    stats = Counter()
    for f, count in orbits(4, signed_four()):
        profile(4, f, stats)
        stats["orbits"] += 1
        stats["tables"] += count
    print("Quadratics", dict(stats), flush=True)
    stats = Counter()
    rng = Random(9348)
    for n in range(3, 10):
        for _ in range(50):
            w = rng.randint(1, 1 << n)
            profile(n, {x: rng.choice((1, 2)) for x in rng.sample(range(1 << n), w)}, stats)
    print("Unrestricted", dict(stats), flush=True)
    exchanges()
