"""Exact integer checks for the signed measure on seven allowed pairs."""
from collections import Counter
from itertools import product

F = range(3)
sites = list(product(F, repeat=2))


def w(x, y):
    return 2 if x % 3 or y % 3 == 0 else -1


def local():
    total = 0
    for s, t in sites:
        norm = {}
        for u, v in sites:
            parts = [0, 0, 0]
            for x, y in sites:
                parts[(u*x + v*y) % 3] += w(x+s, y+t) * w(x-s, y-t)
            assert parts[1] == parts[2]
            norm[u, v] = abs(parts[0] - parts[1])
        cap = 12 if s else 21 if t else 30
        assert min(norm.values()) > 0
        assert max(norm.values()) == cap == norm[0, 0]
        if s == 0:
            assert list(norm.values()).count(cap) == 1
        total += cap
        print("difference", s, t, "amplitudes", list(norm.values()))
    assert total == 144


def maps():
    # A vector map gives the common refinement of its scalar partitions.
    trivial = (frozenset(sites),)
    partitions = {trivial}
    for a, b, c, d, e in product(F, repeat=5):
        sets = tuple(frozenset((x, y) for x, y in sites
                               if (a*x + b*y + c*x*x + d*x*y + e*y*y) % 3 == i)
                     for i in F)
        partitions.update({tuple(sorted((p & q for p in s for q in sets if p & q), key=min))
                           for s in partitions})
    ok = frozenset((x, y) for x, y in sites if w(x, y) == 2)
    assert len(ok) == 7
    valid = set()
    costs = Counter()
    sharp = 0
    for parts in partitions:
        mass = [sum(w(*a) for a in b) for b in parts]
        energy = sum(n*n for n in mass)
        assert energy <= 144
        if energy == 144:
            sharp += 1
            assert len(parts) == 1 or len(parts) == 2 and sorted(map(len, parts)) == [3, 6]
        valid.update(b for b in parts if b <= ok)
        if all(not b & ok or b <= ok for b in parts):
            costs[sum(b <= ok for b in parts)] += 1
    assert min(costs) == 2 and sharp == 2
    assert {b for b in valid if len(b) >= 6} == {frozenset((x, y) for x, y in sites if x)}
    print("partitions", len(partitions), "equality", sharp)
    print("sound nonempty fibers by size", sorted(Counter(map(len, valid)).items()))
    print("separating partitions by legal output count", sorted(costs.items()))


if __name__ == "__main__":
    local()
    maps()
