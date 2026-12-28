"""Exhaustive private-bit, common-bit, and skipped-bit splice controls."""

from fractions import Fraction as Q
from itertools import product


def words(n):
    return list(product((None, 0, 1), repeat=n))


def extends(x, a):
    return all(v is None or u == v for u, v in zip(x, a))


def meet(a, b):
    return all(u is None or v is None or u == v for u, v in zip(a, b))


def separate(a, b):
    return all(u is None or v is None for u, v in zip(a, b))


def covered(a, b, edges):
    if not meet(a, b):
        return True
    return all(0 in (a[i], a[j], b[i], b[j]) for i, j in edges)


def partners(y, a, b, parts, edges, disjoint):
    for c, d in product([e for e in parts if extends(y, e)], repeat=2):
        pairs = ((a, b), (c, d), (a, d), (c, b))
        if disjoint and not all(separate(*g) for g in pairs):
            continue
        if all(meet(i, j) and covered(i, j, edges) for i, j in pairs):
            yield c, d


def splices():
    bits = list(product((0, 1), repeat=3))
    parts = words(3)
    edges = [(0, 1)]
    checked = 0
    varying = 0
    for a, b in product(parts, repeat=2):
        if (
            a[0] is None
            or b[1] is None
            or not separate(a, b)
            or not covered(a, b, edges)
        ):
            continue
        hits = [
            (y, c, d) for y in bits for c, d in partners(y, a, b, parts, edges, True)
        ]
        for (y, c, d), (z, e, f) in product(hits, repeat=2):
            # One further simultaneous splice is legal if compatible.
            if not (covered(c, f, edges) and covered(e, d, edges)):
                continue
            if a[2] is b[2] is None and y[2] != z[2]:
                continue
            assert meet(c, f) and not (y[0] and z[1])
            checked += 1
            varying += tuple(t is None for t in c + d) != tuple(
                t is None for t in a + b
            )
    # Dropping disjointness permits two adaptive trees with no fixed zero.
    a, b = (0, None, None), (None, 0, None)
    y, z = (1, 0, 0), (0, 1, 0)
    c, f = (1, 0, None), (0, 1, None)
    assert (c, b) in set(partners(y, a, b, parts, edges, False))
    assert (a, f) in set(partners(z, a, b, parts, edges, False))
    assert not meet(c, f)
    # Dropping agreement on the gap permits two orientations indexed by it.
    c, d = (1, None, 0), b
    e, f = a, (None, 1, 1)
    assert (c, d) in set(partners(y, a, b, parts, edges, True))
    assert (e, f) in set(partners((0, 1, 1), a, b, parts, edges, True))
    assert not meet(c, f) and all(
        covered(i, j, edges) for i, j in product((a, c, e), (b, d, f))
    )
    assert checked > varying > 0
    return checked, varying


def stars():
    edges = [(0, 2), (1, 2)]
    trials = collisions = 0
    for y in product((0, 1), repeat=3):
        for c, d in partners(
            y, (0, None, None), (None, 0, None), words(3), edges, False
        ):
            trials += 1
            if y[0] and y[1]:
                assert c[2] == d[2] == 0
                collisions += 1
    assert collisions > 0
    return trials, collisions


def price():
    # Three disjoint edges with unnormalised weights 1−t,t,t.
    checked = 0
    for t in (Q(1, 17), Q(1, 2), Q(4, 5)):
        law = {}
        for x in product((0, 1), repeat=6):
            if all(x[j] + x[j + 1] < 2 for j in range(0, 6, 2)):
                law[x] = t ** sum(x) * (1 - t) ** (3 - sum(x)) / (1 + t) ** 3
        assert sum(law.values()) == 1
        for x in law:
            weight = {
                mask: sum(
                    w
                    for y, w in law.items()
                    if all(y[j] == x[j] for j in range(6) if mask >> j & 1)
                )
                for mask in range(64)
            }
            for side in product((0, 1, 2), repeat=6):
                a, b = (
                    sum(1 << j for j, s in enumerate(side) if s == i) for i in (1, 2)
                )
                r = 1
                for j in range(0, 6, 2):
                    if {side[j], side[j + 1]} == {1, 2}:
                        r *= 1 + t if x[j] or x[j + 1] else 1 - t * t
                assert weight[a | b] == r * weight[a] * weight[b]
                checked += 1
    return checked


if __name__ == "__main__":
    print("splices and changed read sets", splices())
    print("star partners and double reads", stars())
    print("three-edge likelihoods", price())
