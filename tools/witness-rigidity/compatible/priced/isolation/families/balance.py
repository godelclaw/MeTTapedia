"""Independently test the incidence bound and the balanced-column construction."""

from fractions import Fraction
from itertools import combinations, islice
from math import comb
from pathlib import Path
from runpy import run_path


def threshold(n, w):
    for m in range(1, n + 1):
        k = min(m // 2, (m*w) // n)
        if comb(m, k) >= n:
            return m, k
    raise AssertionError


def price(m, k):
    return Fraction(1, comb(m - 1, k - 1))


def possible(n, m, w):
    if m < 4 or comb(m - 1, m//2 - 1) < n:
        return False
    for k in range(1, m//2):
        slope = price(m, k) - price(m, k+1)
        if n*price(m, k) + (n*k-m*w)*slope > 1:
            return False
    return True


def exact(n, w):
    cover = run_path(str(Path(__file__).with_name("array.py")))["minimum"]
    tests = list(combinations(range(n), 2))
    rows = [s for s in range(1 << n) if s.bit_count() <= w]
    codes = [sum(1 << (4*k+2*((s >> i) & 1)+((s >> j) & 1))
                 for k, (i, j) in enumerate(tests)) for s in rows]
    both = sum(1 << (4*i+3) for i in range(len(tests)))
    pair_cost = cover(codes, both)
    full_cost = cover(codes, (1 << (4*len(tests))) - 1)
    limit, _ = threshold(n, w)
    assert max(limit, pair_cost) <= full_cost <= limit + pair_cost + 1
    assert possible(n, full_cost, w)
    print(n, w, limit, pair_cost, full_cost)


def construct(n, w):
    m, k = threshold(n, w)
    cols = {frozenset(c) for c in islice(combinations(range(m), k), n)}
    moves = 0
    while True:
        deg = [sum(y in c for c in cols) for y in range(m)]
        x, y = deg.index(max(deg)), deg.index(min(deg))
        if deg[x] <= deg[y] + 1:
            break
        c = min((c for c in cols if x in c and y not in c and c ^ {x, y} not in cols),
                key=sorted)
        cols.remove(c)
        cols.add(c ^ {x, y})
        moves += 1
    assert len(cols) == n and max(deg) <= w
    rows = [{i for i, c in enumerate(cols) if j in c} for j in range(m)]
    groups = [set(range(i, min(i + w//2, n))) for i in range(0, n, w//2)]
    rows.extend(x | y for x, y in combinations(groups, 2))
    rows.append(set())
    assert all(len(s) <= w for s in rows)
    for i, j in combinations(range(n), 2):
        assert len({(i in s, j in s) for s in rows}) == 4
    return moves


def main():
    print("columns cap threshold pair array")
    for n in range(2, 7):
        for w in range(2, n + 1):
            exact(n, w)
    print(sum(construct(n, w) for n in range(2, 41) for w in range(2, n+1)), "moves")
    for n in range(4, 101):
        for w in range(2, n+1):
            m, _ = threshold(n, w)
            assert not possible(n, m-1, w)


if __name__ == "__main__":
    main()
