"""Direct construction at a boundary of the inverse problem."""
from itertools import combinations
from math import comb


def inverse(n, spare):
    # The next larger width would need at least one more pair row.
    k = 2
    u = k + 1
    m = comb(n, 2) + spare
    assert 0 <= spare < n and comb(n + 1, 2) > m
    ell = k*u
    t = n - (u + 2)*u
    assert t >= 4*k*ell
    assert 2*k*ell*m*k*(k - 1) <= (2*k*ell + 1)*t*t

    rows = {pair for pair in combinations(range(n), 2)}
    rows.update((i,) for i in range(spare))
    assert len(rows) == m
    old = [set() for _ in range(n + 1)]
    for j, row in enumerate(rows):
        for x in row + (n,):
            old[x].add(j)
    assert len(set(map(frozenset, old))) == n + 1
    assert all(x < old[-1] for x in old[:-1])
    # Each such column needs a positive outside the universal column.
    cost = (n + u - 1)//u
    assert (cost - 1)*u < n
    new = [set(range(i, n, cost)) for i in range(cost)]
    assert max(map(len, new)) <= u
    cols = [c.copy() for c in old]
    for j, row in enumerate(new, start=m):
        for x in row:
            cols[x].add(j)
    checked = 0
    for x, y in combinations(cols, 2):
        assert not x.isdisjoint(y)
        assert not x.issubset(y) and not y.issubset(x)
        assert any(j not in x and j not in y for j in range(m, m + cost))
        checked += 1
    print(f"{m} old tests, {n + 1} columns, {cost} new tests, {checked} pairs")


def small():
    # An optimum 11-cover need not distinguish the objects.
    tests = [set(s) for i in range(5) for s in combinations(range(5), i)]
    best = [len(tests)]*2
    for cost in range(5):
        for rows in combinations(tests, cost):
            cols = [frozenset(j for j, r in enumerate(rows) if x in r)
                    for x in range(5)]
            if all(x & y for x, y in combinations(cols, 2)):
                best[0] = min(best[0], cost)
                if len(set(cols)) == 5:
                    best[1] = min(best[1], cost)
    print("minimum with and without distinctness", best[::-1])
    assert best == [3, 4]


if __name__ == "__main__":
    small()
    inverse(780, 0)
    inverse(780, 779)
    inverse(781, 0)
