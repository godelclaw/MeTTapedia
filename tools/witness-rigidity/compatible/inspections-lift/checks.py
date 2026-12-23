"""Direct enumeration of inspections and the six-name extremal incidence table."""

from collections import Counter
from itertools import combinations, product
from math import comb


def masks(m, k):
    return [s for s in range(1 << m) if s.bit_count() == k]


def layout(m, k):
    faces = masks(m, k)
    return [[i for i, face in enumerate(faces) if not (face >> a) & 1]
            for a in range(m)]


def lines(bit, route, m):
    # Exactly the strings on this route with the specified parity.
    for pattern in range(1 << len(route)):
        if pattern.bit_count() % 2 == bit:
            yield sum(((pattern >> j) & 1) << (m * i) for j, i in enumerate(route))


def verify(m, k):
    routes = layout(m, k)
    n = comb(m, k)
    tape = 1 << sum(len(route) - 1 for route in routes)
    rows = []
    for z in range(1 << m):
        wires = [[v << a for v in lines((z >> a) & 1, route, m)]
                 for a, route in enumerate(routes)]
        rows.append([sum(row) for row in product(*wires)])
        assert len(set(rows[-1])) == tape
    pairs = 0
    for region in range(1 << n):
        mask = sum(((1 << m) - 1) << (i * m) for i in range(n) if region >> i & 1)
        full = sum(1 << a for a, route in enumerate(routes)
                   if all(region >> i & 1 for i in route))
        images = [Counter(x & mask for x in row) for row in rows]
        for x, y in combinations(range(1 << m), 2):
            equal = (x & full) == (y & full)
            assert (images[x] == images[y]) == equal
            assert images[x].keys().isdisjoint(images[y]) != equal
            pairs += 1
        # A signed difference of mass functions of equal sum, before normalization.
        d = [z.bit_count() * 2 - m for z in range(1 << m)]
        left, right = Counter(), Counter()
        for z, row in enumerate(images):
            left[z & full] += d[z]
            for a, count in row.items():
                right[a] += count * d[z]
        assert tape * sum(map(abs, left.values())) == sum(map(abs, right.values()))
    return pairs


def six():
    faces = masks(6, 2)
    routes = layout(6, 2)
    left = {**{z: 4 for z in masks(6, 1)}, 63: 1}
    right = {**{z: 1 for z in faces}, 0: 10}
    assert sum(left.values()) == sum(right.values()) == 25
    assert min(map(len, routes)) == max(map(len, routes)) == 10

    def project(law, face):
        c = Counter()
        for z, n in law.items():
            c[z & face] += n
        return c

    for s in range(64):
        if s.bit_count() <= 2:
            assert project(left, s) == project(right, s)
        if s.bit_count() == 3:
            assert project(left, s) != project(right, s)
    # For every possible set of survivors on the all-success record, check
    # directly which faces could be left uncovered by the corresponding pair.
    candidates = [s for s in range(64) if s.bit_count() <= 2]
    available = [[s for s in candidates if s & f == f] for f in faces]
    assert available == [[f] for f in faces]
    for a in range(6):
        assert routes[a] == [i for i, (f,) in enumerate(available) if not (f >> a) & 1]
    for j in range(7):
        for subset in combinations(routes, j):
            joint = set(range(15)).intersection(*subset)
            assert len(joint) == comb(6 - j, 2)
    print("Six names, 15 forced positions, 10 per check, all 64 intersections")


if __name__ == "__main__":
    total = sum(verify(m, k) for m in range(1, 5) for k in range(m))
    print(f"{total} assignment pairs and regions checked")
    six()
