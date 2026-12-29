"""Exact controls for zero conditioning, fresh neighbors and the live-edge price."""
from fractions import Fraction as Q
from itertools import combinations, product


def cubes():
    n = 6
    edges = list(product(range(3), range(3, 6)))
    words = range(1 << n)
    pins = codes = forbidden = 0
    for g in range(1 << len(edges)):
        nb = [0] * n
        for e, (i, j) in enumerate(edges):
            if g & (1 << e):
                nb[i] |= 1 << j
                nb[j] |= 1 << i
        legal = [x for x in words if not any((x >> i) & 1 and x & nb[i] for i in range(n))]
        weights = {x: 179 ** (n - x.bit_count()) for x in legal}
        dark = [sum(w for x, w in weights.items() if not x & s) for s in words]
        for s in words:
            for i in range(n):
                b = 1 << i
                if b & s:
                    continue
                pins += 1
                hits = dark[s] - dark[s | b]
                assert hits * 180 == dark[s | nb[i]]
                assert 50000 * hits >= 159 * dark[s] and 180 * hits <= dark[s]
        # Check the neighborhood argument only where the two-site bound holds.
        if any((nb[i] & nb[j]).bit_count() > 2 for i, j in combinations(range(n), 2)):
            forbidden += 1
            continue
        for i, j in edges:
            if not (1 << i) & nb[j]:
                continue
            both = nb[i] | nb[j]
            for u in range(n):
                if u not in (i, j) and both & (1 << u):
                    assert (nb[u] & both).bit_count() <= 2
                    codes += 1
    print(pins, codes, forbidden)


def degree_hundred():
    activity = Q(1, 179)
    assert Q(179, 180)**100 / 180 > Q(159, 50000)
    assert Q(49841, 50000)**98 / 180 < Q(41, 10000)
    target = Q(438, 1000)
    assert Q(179, 180)**2 * Q(9959, 10000)**198 > target
    assert target * Q(9999, 100) - 43 - Q(10, 180) > Q(100, 200)

    # Central edge of a tree, with 99 children per endpoint and k leaves per child.
    # Divide by the common weight of all leaves with their parents inactive.
    def tree(k):
        a = (1 + activity / (1 + activity)**k)**99
        return 1 / (a*a + 2*activity*a)

    # K_100,100 has the degree property but violates the common-neighbor bound.
    complete = 1 / (2 * (1 + activity)**100 - 1)
    assert max(complete, tree(0)) < target < tree(99)
    print(*(round(float(p), 6) for p in (tree(99), complete, tree(0))))


if __name__ == "__main__":
    cubes()
    degree_hundred()
