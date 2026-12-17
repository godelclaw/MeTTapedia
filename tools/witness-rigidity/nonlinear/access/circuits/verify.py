"""Finite controls for joint degree, affine queries and adaptive recovery."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb

F = range(3)


def dot(a, x):
    return sum(i*j for i, j in zip(a, x, strict=True)) % 3


def capacity(m, length, d, c):
    """Truncate the block generating polynomial after degree c."""
    coeff = Counter()
    for k in range(length+1):
        loss = max(0, 2*k-length-d)
        if loss <= c:
            coeff[loss] += comb(length, k)
    row = [1]+[0]*c
    for _ in range(m):
        row = [sum(v*row[t-k] for k, v in coeff.items() if k <= t)
               for t in range(c+1)]
    return sum(row)


def joint():
    for m in range(1, 4):
        for length in range(1, 5):
            for d in (0, 1, 2):
                counts = Counter()
                for x in product(range(2), repeat=m*length):
                    loads = [2*sum(x[i:i+length])-length-d
                             for i in range(0, len(x), length)]
                    worst = max(sum(b*w for b, w in zip(s, loads, strict=True))
                                for s in product(range(2), repeat=m))
                    assert worst == sum(max(v, 0) for v in loads)
                    counts[worst] += 1
                for c in range(m*length+1):
                    assert capacity(m, length, d, c) == sum(v for k, v in counts.items() if k <= c)
    for m, n, q in [(32, 255, 8), (32, 255, 16), (32, 255, 32), (64, 255, 64)]:
        joint_count = capacity(m, n, 1, 2*q)
        separate = capacity(1, n, 1+2*q, 0)**m
        branch = 3**q * (1 << (m*(n-1)))
        size = 1 << (m*n)
        bits = m*n + 1 - joint_count.bit_length()
        assert (1 << max(0, bits-1))*joint_count < size <= (1 << bits)*joint_count
        print("blocks length queries", m, n, q, "joint, separate, tree, advice bits",
              *(f"{v/size:.10g}" for v in (joint_count, separate, min(branch, size))), bits)


def table(n, length):
    """Rows for affine interpolation in raw sign coordinates."""
    points = tuple(product((1, 2), repeat=n))
    rows = []
    for x in points:
        y = [2 if (sum(x[i:i+length])-length) % 2 else 1
             for i in range(0, n, length)]
        rows.append((1,)+x+tuple(y))
    return points, rows


def affine_rank(rows, n, mask):
    """Rank of [1 | x] if all targets interpolate, and -1 on failure."""
    basis = {}
    while mask:
        b = mask & -mask
        mask -= b
        v = rows[b.bit_length()-1]
        for j in range(n+1):
            if not v[j]:
                continue
            if j not in basis:
                basis[j] = tuple(t*v[j] % 3 for t in v)
                break
            v = tuple((u-v[j]*t) % 3 for u, t in zip(v, basis[j], strict=True))
        else:
            if any(v):
                return -1
    return len(basis)


def fixed_and_adaptive():
    points, rows = table(6, 2)
    all_points = (1 << len(points))-1
    queries = []
    for a in product(F, repeat=6):
        # Translation and nonzero rescaling only rename the three children.
        if next((v for v in a if v), 0) != 1:
            continue
        parts = [0]*3
        for j, x in enumerate(points):
            parts[dot(a, x)] |= 1 << j
        queries.append(tuple(parts))
    assert len(queries) == 364

    @lru_cache(None)
    def enough(mask):
        return affine_rank(rows, 6, mask) >= 0

    fixed = sum(all(enough(p & q) for p in P for q in Q)
                for P, Q in combinations(queries, 2))
    assert fixed == 0
    assert not any(all(map(enough, P)) for P in queries)
    possible = sum(all(any(all(enough(p & q) for q in Q) for Q in queries)
                       for p in P) for P in queries)
    assert possible
    print("three pairs, fixed pairs tested", comb(len(queries), 2),
          "successful", fixed, "adaptive first probes", possible)
    assert all_points == sum(queries[0])

    # The explicit protocol recovers all three selected signs.
    seen = set()
    for x, y, z in product((1, 2), repeat=3):
        t = (x+y+z) % 3
        seen.add((t, z if t == 0 else (y-z) % 3))
    assert len(seen) == 8

    # A single transcript can have affine dimension greater than m.
    points, rows = table(8, 2)
    forms = [(1, 1, 1, 2, 1, 1, 0, 1), (0, 1, 1, 2, 0, 0, 2, 2),
             (1, 1, 0, 1, 0, 2, 0, 2)]
    groups = Counter()
    for j, x in enumerate(points):
        groups[tuple(dot(a, x) for a in forms)] += 1 << j
    counter = [(k, m.bit_count()) for k, m in groups.items()
               if affine_rank(rows, 8, m) == 6]
    print("four pairs, dimension-five leaves", counter)
    assert any(n == 8 for _, n in counter)


def partitions():
    """Check all one-row sketches on four bits."""
    all_bits = tuple(product(range(2), repeat=4))
    for a in product(F, repeat=4):
        shifts = [d for d in product(F, repeat=4) if not dot(a, d)]
        witness = next((i, d, e) for i in (0, 2) for d in shifts for e in shifts
                       if d[i] and e[i+1] and not any(u*v for u, v in zip(d, e, strict=True)))
        i, d, e = witness
        u = [tuple(int(t == v) for t in d) for v in (1, 2)]
        w = [tuple(int(t == v) for t in e) for v in (1, 2)]
        rectangle = [tuple(x+y for x, y in zip(l, r, strict=True)) for l in u for r in w]
        assert all(x in all_bits for x in rectangle)
        assert len({dot(a, x) for x in rectangle}) == 1
        b, c, f, g = (x[i]*x[i+1] for x in rectangle)
        assert (b+g-c-f) % 3


def balanced():
    """All nonempty subsets of the ternary plane and their best first split."""
    Y = tuple(product(F, repeat=2))
    for bits in range(1, 1 << len(Y)):
        xs = [x for i, x in enumerate(Y) if (bits>>i) & 1]
        n = len(xs)
        bins = [Counter(dot(a, x) for x in xs) for a in Y]
        energy = [sum(t*t for t in b.values()) for b in bins]
        assert sum(energy) == 3*n*(n+2)
        b = bins[energy.index(min(energy))]
        if n > 1:
            assert all((3*b[v]-n)**2 < 4*n for v in F)
        if n <= 3:
            assert max(b.values()) == 1
    print("balanced splits", (1 << len(Y))-1)


if __name__ == "__main__":
    joint()
    partitions()
    balanced()
    fixed_and_adaptive()
