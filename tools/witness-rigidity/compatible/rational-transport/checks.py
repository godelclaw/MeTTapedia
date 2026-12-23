"""Cross-check categorical uniqueness against simultaneous transport vertices.

All calculations use exact integers, with primitive positive solutions scaled
to a common list length equal to the sum of the left weights.
"""

from collections import Counter
from fractions import Fraction
from random import Random
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd


def ray(width, rows):
    """Return a primitive positive null vector exactly when nullity is one."""
    pivots = {}
    for row in rows:
        a = list(row)
        for i in sorted(pivots):
            if a[i]:
                b = pivots[i]
                a = [b[i] * x - a[i] * y for x, y in zip(a, b)]
                g = gcd(*a)
                if g:
                    a = [v // g for v in a]
        j = next((i for i, v in enumerate(a) if v), None)
        if j is not None:
            pivots[j] = a
            if len(pivots) == width:
                return None
    if len(pivots) != width - 1:
        return None
    u = [int(i not in pivots) for i in range(width)]
    for j in sorted(pivots, reverse=True):
        a = pivots[j]
        t = -sum(x * y for x, y in zip(u, a))
        k = abs(a[j]) // gcd(t, a[j])
        u = [x * k for x in u]
        u[j] = t * k // a[j]
        if u[j] <= 0:
            return None
    assert gcd(*u) == 1
    return tuple(u)


def partitions(m, n):
    """All set partitions with every cell meeting both sides."""
    def extend(cells, i):
        if i == m + n:
            if all(cell[-1] >= m for cell in cells):
                yield tuple(tuple((1 if j < m else -1) if j in cell else 0
                                  for j in range(m+n)) for cell in cells)
            return
        for j in range(len(cells)):
            new = list(cells)
            new[j] = new[j] + [i]
            yield from extend(new, i+1)
        if i < m:
            yield from extend(cells + [[i]], i+1)
    yield from extend([], 0)


def categorical(m, n, k):
    tests = set()
    for data in combinations_with_replacement(partitions(m, n), k):
        a = ray(m+n, (row for reading in data for row in reading))
        if a is not None:
            assert sum(a[:m]) == sum(a[m:]) <= min(k+1, m+n) ** (m+n)
            tests.add(a)
    return tests


def graphs(m, n):
    edges = list(product(range(m), range(n)))
    for size in range(max(m, n), m+n):
        for g in combinations(edges, size):
            if len({x for x, _ in g}) == m and len({y for _, y in g}) == n:
                yield g


def direct(m, n, k):
    """Use only the original plan variables, without any component labels."""
    tests, count = set(), 0
    for data in combinations_with_replacement(graphs(m, n), k):
        if sum(map(len, data)) > 1 + (k-1)*(m+n-1):
            continue
        entries = [(i, x, y) for i, g in enumerate(data) for x, y in g]
        rows = []
        for j in range(1, k):
            for side, size in enumerate((m, n)):
                for z in range(size):
                    rows.append([(int(i == j)-int(i == 0)) * int((x, y)[side] == z)
                                 for i, x, y in entries])
        a = ray(len(entries), rows)
        if a is not None:
            count += 1
            pair = tuple(sum(t for t, (i, x, y) in zip(a, entries)
                             if i == 0 and (x, y)[side] == z)
                         for side, size in enumerate((m, n)) for z in range(size))
            assert gcd(*pair) == 1
            tests.add(pair)
    return tests, count


def audit(m, n, k):
    sizes = Counter()
    vertices = 0
    for i, j in product(range(1, m+1), range(1, n+1)):
        tests = categorical(i, j, k)
        other, v = direct(i, j, k)
        assert tests == other
        vertices += v
        for t in tests:
            sizes[sum(t[:i])] += comb(m, i)*comb(n, j)
    if k == 1:
        assert sizes == {1: m*n}
    if k == 2:
        assert sizes == {r: comb(m, r)*comb(n, r) for r in range(1, min(m, n)+1)}
    print(m, n, k, "by least denominator", dict(sorted(sizes.items())))
    return sizes, vertices

def stress():
    # 2 x 3, with arbitrary unequal and signed common and individual prices.
    # A two-row transport problem is a fractional knapsack in the first row.
    def value(c, w):
        order = sorted(range(3), key=lambda j: c[j] - c[j+3])
        a = w[0]
        total = 0
        for j in order:
            b = min(a, w[2+j])
            total += b*c[j] + (w[2+j]-b)*c[j+3]
            a -= b
        assert not a
        return total

    def suite():
        for i in (1, 2):
            for j in (1, 2, 3):
                for w in categorical(i, j, 3):
                    for left in combinations(range(2), i):
                        for right in combinations(range(2, 5), j):
                            a = dict(zip(left + right, w))
                            yield tuple(a.get(t, 0) for t in range(5))

    def candidates():
        for m in range(1, 8):
            for x, y in product(range(m+1), repeat=2):
                for z in range(m-y+1):
                    yield x, m-x, y, z, m-y-z

    small = set(suite())
    full = set(candidates())
    assert len(small) == 11 and small <= full
    rng = Random(53)
    for _ in range(200):
        c, *d = [tuple(rng.randrange(-10, 11) for _ in range(6)) for _ in range(4)]

        def gain(w):
            return Fraction(value(c, w)-sum(value(t, w) for t in d), w[0]+w[1])

        assert max(map(gain, full)) == max(map(gain, small))
    print("200 signed price families,", len(small), "tests versus", len(full), "list pairs")


if __name__ == "__main__":
    for k in (1, 2, 3):
        data, number = audit(2, 3, k)
        print("checked", number, "rigid arrays up to support choice and plan order")
        square, total = audit(3, 3, k)
        print("checked", total, "rigid arrays up to support choice and plan order")
    assert square == {1: 9, 2: 9, 3: 13, 4: 9}
    stress()
