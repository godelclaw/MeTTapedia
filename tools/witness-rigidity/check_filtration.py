"""Cross-check the residual dimension, its order profile and bit restrictions.

Enumerate by coefficient vectors and by the independent half-table search
in check_fields. Quotient only by cube symmetries and a global sign. Use
raw row reduction on the support. No third-party modules are required.
"""
from collections import Counter
from itertools import permutations, product

from check_fields import moment, order_three
from check_interpolation import coefficients


def normalize(t):
    k = min(t)
    return tuple(sorted((x, a*t[k] % 3) for x, a in t.items()))


def orbits(n, tables):
    maps = []
    for p in permutations(range(n)):
        perm = [sum((x >> i & 1) << j for i, j in enumerate(p)) for x in range(1 << n)]
        maps.extend(tuple(x ^ a for x in perm) for a in range(1 << n))
    seen = set()
    for t in tables:
        if normalize(t) in seen:
            continue
        orbit = {normalize({row[x]: v for x, v in t.items()}) for row in maps}
        seen.update(orbit)
        yield t, len(orbit)


def signed_four():
    """Nonzero quadratic polynomials on four bits, up to scale."""
    masks = [s for s in range(16) if s.bit_count() <= 2]
    for coeff in product(range(3), repeat=len(masks)):
        if next((a for a in coeff if a), 0) != 1:
            continue
        v = [0]*16
        for s, a in zip(masks, coeff):
            v[s] = a
        for i in (1, 2, 4, 8):
            for x in range(16):
                if x & i:
                    v[x] = (v[x]+v[x-i]) % 3
        yield {x: a*(-1)**x.bit_count() % 3 for x, a in enumerate(v) if a}


def rank(rows):
    basis = {}
    for u in rows:
        for i in range(len(u)):
            a = u[i]
            if a:
                if i not in basis:
                    basis[i] = tuple(a*x % 3 for x in u)
                    break
                u = tuple((x-a*y) % 3 for x, y in zip(u, basis[i]))
    return len(basis)


def profile(n, m, table, pivot, stats):
    """Enumerate all weighted centered forms using projected signed means."""
    w, unit = len(table), 1 << m
    cells = {}
    for x in table:
        cells.setdefault(x & pivot, []).append(x)
    assert len(cells) == unit
    coordinates = [tuple(x >> i & 1 for x in table) for i in range(n)]
    r = rank(coordinates+[(1,)*w])-m-1
    assert 0 <= r <= 3
    generators = []
    for i, row in enumerate(coordinates):
        if pivot >> i & 1:
            continue
        pred = {}
        for y, block in cells.items():
            mass = sum(table[x] for x in block) % 3
            assert mass
            pred[y] = mass*sum(table[x]*(x >> i & 1) for x in block) % 3
        v = tuple(table[x]*(a-pred[x & pivot]) % 3 for x, a in zip(table, row))
        assert rank([*coordinates, (1,)*w, tuple(a*v[j] % 3
                    for j, a in enumerate(table.values()))]) == r+m+1
        if rank([*generators, v]) > len(generators):
            generators.append(v)
    assert len(generators) == r, (n, m, table, pivot, generators, r)
    depth = {}
    for c in product(range(3), repeat=r):
        vector = tuple(sum(a*v[j] for a, v in zip(c, generators)) % 3 for j in range(w))
        if not any(vector):
            depth[vector] = n+5
            continue
        dist = dict(zip(table, vector))
        depth[vector] = min(s.bit_count() for s in range(1 << n) if moment(dist, s, 3))
    assert min(depth.values()) >= m-1
    dims = tuple(rank(v for v in depth if depth[v] >= k) for k in (m-1, m, m+1, m+2))
    cost = sum(a*b for a, b in zip(dims, (1, 1, 2, 4)))
    assert unit*(4+cost) <= 4*w, (table, pivot, dims)
    if 4*w < 7*unit:
        assert r <= 2 and max(map(len, cells.values())) <= 4
    stats["pivots"] += 1
    stats["tight"] += 4*w == unit*(4+cost)
    stats["tight rank three"] += r == 3 and 4*w == unit*(4+cost)
    stats["largest cell"] = max(stats["largest cell"], max(map(len, cells.values())))
    stats["largest rank"] = max(stats["largest rank"], r)
    for i in range(n):
        if not pivot >> i & 1:
            continue
        restricted = {v: tuple(0 if x >> i & 1 else a for x, a in zip(table, v))
                      for v in depth}
        for level in (1, 2):
            crossing = any(depth.get(u, n+5) < m+level-1 <= depth[v]
                           for v, u in restricted.items())
            stats[f"lost cancellation at level {level}"] += crossing
            stats["tight with lost cancellation"] += crossing and 4*w == unit*(4+cost)
    return dims


def inspect(n, tables):
    stats = Counter()
    for t, size in tables:
        stats["orbits"] += 1
        stats["tables"] += size
        coeff = coefficients([t.get(x, 0)*(-1)**x.bit_count() % 3 for x in range(1 << n)], 3)
        d = max(s.bit_count() for s, a in enumerate(coeff) if a)
        for key, a in enumerate(coeff):
            if a and key.bit_count() == d:
                profile(n, n-d, t, (1 << n)-1-key, stats)
    print(n, dict(stats), flush=True)
    return stats


if __name__ == "__main__":
    assert inspect(4, orbits(4, signed_four()))["tables"] == (3**11-1)//2
    inspect(5, orbits(5, order_three(3, 13)))
    seven = {x: (-1)**x.bit_count() % 3 for x in (127, 112, 76, 62, 61, 43, 23)}
    result = inspect(7, [(seven, 1)])
    assert result["tight rank three"] == result["pivots"] > 0
    # Bit 0 selects a pair parallel to bit 1. Its indicator on either
    # side is a physical bit. Their sum has an extra order of cancellation.
    example = {0: 1, 1: 2, 4: 1, 6: 2, 9: 2, 11: 1}
    demo = Counter()
    assert profile(4, 1, example, 1, demo) == (3, 3, 1, 0)
    assert demo["tight with lost cancellation"] == 1
    print("exceptional split", dict(demo))
