"""Check the first failure after completing the transition relation.

Search combinations of all simple cycles. Independent integer calculation,
with no dual multiplier used in the search.
"""

from fractions import Fraction
from itertools import permutations
from math import floor, gcd

from delay import realize


def bezout(u, w):
    return next((v, z) for v in range(u) for z in range(1, w+1)
                if u*z-w*v == 1)


def skeleton(l, x, y, h, u, w):
    a, b = l+x, l+y
    v, z = bezout(u, w)
    length = a*w+b*u
    t = Fraction(a*z+b*v, length)
    # Index the common path before both arms, in reverse order of traversal.
    root = 0
    tail = list(range(l, -1, -1))
    first = [root, *range(l+x-1, l, -1), *tail]
    second = [root, *range(l+x+y-2, l+x-1, -1), *tail]
    c, p = {}, {}
    for table, totals in [(c, (u, w)), (p, (v, z))]:
        for path, prices in zip((first, second), realize(l, x, y, h, *totals)):
            for edge, cost in zip(zip(path, path[1:]), prices[l:]+prices[:l]):
                assert table.setdefault(edge, cost) == cost
    return c, p, length, t, (first, second)


def complete(l, x, y, h, u, w):
    c, p, length, t, paths = skeleton(l, x, y, h, u, w)
    n = l+x+y-1
    f = {0: Fraction(0)}
    for path in paths:
        for i, j in zip(path, path[1:]):
            value = f[i]+p[i, j]-t*c[i, j]-Fraction(1, length)
            assert f.setdefault(j, value) == value
    q = {e: p[e]-floor(f[e[1]])+floor(f[e[0]]) for e in p}
    for e in permutations(range(n), 2):
        c.setdefault(e, 0)
        q.setdefault(e, -1)
        assert abs(c[e]) <= h and abs(q[e]) <= h
    return n, c, q, length


def totals(n, c, p):
    for k in range(2, n+1):
        for nodes in permutations(range(n), k):
            if nodes[0] == min(nodes):
                edges = list(zip(nodes, nodes[1:]+nodes[:1]))
                yield k, sum(c[e] for e in edges), sum(p[e] for e in edges)


def first(n, c, p, stop):
    # For equal length and c-total it suffices to keep the largest p-total.
    rows = {}
    for k, s, t in totals(n, c, p):
        rows[k, s] = max(t, rows.get((k, s), t))
    dp = [{} for _ in range(stop+1)]
    dp[0][0] = 0
    for i, step in enumerate(dp):
        if any(s <= 0 < t for s, t in step.items()):
            return i
        for (k, r), v in rows.items():
            if i+k > stop:
                continue
            target = dp[i+k]
            for s, t in step.items():
                target[s+r] = max(v+t, target.get(s+r, v+t))
    return None


def check():
    count = 0
    for n in range(3, 8):
        t, s = (n+1)//2, (n+2)//2
        args = t-1, t, s-t+1, 1, 1, s
        m, c, p, length = complete(*args)
        assert m == n and first(m, c, p, length) == (n+1)**2//2
    for l, x, y in [(0, 2, 2), (1, 2, 1), (2, 2, 1),
                    (1, 2, 2), (1, 3, 2), (0, 3, 3)]:
        for h in range(1, 4):
            for u in range(1, (l+x)*h+1):
                for w in range(1, (l+y)*h+1):
                    if u+w > (x+y)*h or gcd(u, w) != 1:
                        continue
                    m, c, p, length = complete(l, x, y, h, u, w)
                    assert first(m, c, p, length) == length
                    count += 1
    print("unit extremizers 3..7, additional complete tables", count)


if __name__ == "__main__":
    check()
