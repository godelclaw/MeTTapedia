"""Independent finite tests for approximate splicing."""

from itertools import product
from math import comb


def splices():
    bits = tuple(product((0, 1), repeat=3))
    partial = tuple(product((-1, 0, 1), repeat=3))

    def fits(a, x):
        return all(i < 0 or i == j for i, j in zip(a, x))

    def conflicts(x):
        return x[2] * (x[0] + x[1])

    costs = {}
    for a, b in product(partial, repeat=2):
        ok = [x for x in bits if fits(a, x) and fits(b, x)]
        if ok:
            maximal = tuple(int(i != 0 and j != 0) for i, j in zip(a, b))
            costs[a, b] = max(map(conflicts, ok))
            assert maximal in ok and conflicts(maximal) == costs[a, b]
    checked = 0
    anchors = [(a, b) for a, b in costs if a[2] == b[2] == a[1] == b[0] == -1]
    for a, b in anchors:
        for u, v in costs:
            if (a, v) not in costs or (u, b) not in costs:
                continue
            for y in bits:
                if fits(u, y) and fits(v, y):
                    hit = y[0] * y[1]
                    double = int(u[2] == v[2] == 0)
                    assert hit <= double + costs[a, v] + costs[u, b]
                    checked += 1
    # Both original pairs admit only conflict-free completions. Each
    # crossed pair has one conflict, at a different center.
    a, b = (0, -1, -1), (-1, 0, -1)
    u, v = (1, -1, 0), (-1, 1, -1)
    r, s = (1, -1, -1), (-1, 1, 0)
    assert costs[a, b] == costs[u, v] == costs[r, s] == 0
    assert costs[a, v] + costs[a, s] == costs[u, b] + costs[r, b] == 1
    assert all(fits(t, (1, 1, 0)) for t in (u, v, r, s))
    assert all(not (l[2] == w[2] == 0) for l, w in ((u, v), (r, s)))
    print("compatible pairs", len(costs), "star instances", checked, "two exceptions attained")


def orientations(h):
    full = (1 << h) - 1
    checked = 0
    for mask in range(1, 1 << (1 << h)):
        family = [i for i in range(1 << h) if mask >> i & 1]
        g = max((x & (full ^ y)).bit_count() for x, y in product(family, repeat=2))
        words = {x ^ family[0] for x in family}
        assert len(words) == len(family)
        assert max(map(int.bit_count, words)) <= 2*g
        assert len(words) <= sum(comb(h, i) for i in range(2*g+1))
        checked += 1
    return checked


def masses(h):
    # Numerators for 00, 10, 01 are 299, 1, 1, respectively.
    table = {}
    for row in product((0, 1, 2), repeat=h):
        key = tuple(2 if x else 0 for x in row)
        weight = 299**row.count(0)
        assert weight == 299**key.count(0)
        table[key] = weight
    assert sum(table.values()) == 300**h
    assert sum(w * (1 << (h - k.count(0))) for k, w in table.items()) == 301**h
    return 3**h


def volumes():
    checked = 0
    for d in (1, 2, 3, 5, 10, 31):
        for k in (1, 2, 8, 24, 64, 127, 512, 789):
            n, g = 2*d*k, k//(8*d)
            assert sum(comb(n, i) for i in range(2*g+1)) <= 2**(2*k)
            checked += 1
    print("volume checks", checked)


if __name__ == "__main__":
    splices()
    print("orientation families", sum(map(orientations, range(5))))
    print("three-point words", sum(map(masses, range(12))))
    volumes()
