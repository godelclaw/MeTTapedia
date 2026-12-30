"""Independently enumerate maximal free sets allowed by the pair tests."""
from itertools import combinations, product
from math import comb


def cliques(neighbors, pool, used=0, prefix=0):
    if not pool | used:
        yield prefix
        return
    pivot = ((pool | used) & -(pool | used)).bit_length() - 1
    todo = pool & ~neighbors[pivot]
    while todo:
        bit = todo & -todo
        adj = neighbors[bit.bit_length() - 1]
        yield from cliques(neighbors, pool & adj, used & adj, prefix | bit)
        pool ^= bit
        todo ^= bit
        used |= bit


def check(s, b, h, c, e):
    m = s * h
    l = s + c + 1 - b
    free = {}
    pads = {}
    for j, parts in enumerate(combinations(range(s), b)):
        pads[parts] = block = ((1 << l) - 1) << (m + j * l)
        for xs in product(range(h), repeat=b):
            front = sum(1 << (i * h + x) for i, x in zip(parts, xs))
            free[front] = front | block
    n = m + len(pads) * l + e
    a = n - (s + c + 1)
    assert len(free) == comb(s, b) * h ** b
    assert all(n - x.bit_count() == a for x in free.values())
    neigh = [0] * n
    for frame in free.values():
        for i in range(n):
            if frame >> i & 1:
                neigh[i] |= frame ^ (1 << i)
    maximal = list(cliques(neigh, (1 << (n - e)) - 1))
    wide = [x for x in maximal if n - x.bit_count() <= a + c]
    assert set(wide) == set(free.values())
    assert all(sum(x & t == t for x in wide) == 1 for t in free)
    if (s, b, h, c, e) == (3, 2, 10, 0, 0):
        concrete(free, pads, neigh, maximal)
    return len(maximal), len(wide)


def concrete(free, pads, neigh, maximal):
    # Lower certificate. Each maximal allowed clique has weight at most three.
    weights = {edge: 1 for edge in free}
    for (i, _), block in pads.items():
        for x in range(10):
            weights[(block & -block) | (1 << (10 * i + x))] = 2
    assert sum(weights.values()) == 360
    assert all(sum(w for e, w in weights.items() if not e & ~q) <= 3 for q in maximal)
    # A Latin square of order ten by prolonging the midpoint table mod nine.
    # Split the ten triples in a transversal into three padded pairs apiece.
    result = set()
    for x, y in product(range(10), repeat=2):
        z = (9 if x == y else min(x, y) if 9 in (x, y) else 5 * (x + y) % 9)
        t = [1 << x, 1 << (10 + y), 1 << (20 + z)]
        if x == y == 9 or x < 9 and y == (x + 1) % 9:
            for (i, j), p in pads.items():
                result.add(p | t[i] | t[j])
        else:
            result.add(sum(t))
    assert len(result) == 120
    for i, row in enumerate(neigh):
        covered = 0
        for t in result:
            if t >> i & 1:
                covered |= t
        assert covered == row | (1 << i)
    print("36 sites, width 32, exact rewritten sizes", len(free), len(result))


def main():
    cases = [(3, 2, 10, 0, 0)]
    cases += [(s, b, h, c, e) for s in range(3, 6) for b in range(2, s + 1)
              for h in (2, 3) for c in (0, 1, 4) for e in (0, 2)]
    out = [check(*case) for case in cases]
    print(len(out), "instances", sum(x for x, _ in out), "maximal cliques",
          sum(y for _, y in out), "within width cap")


if __name__ == "__main__":
    main()
