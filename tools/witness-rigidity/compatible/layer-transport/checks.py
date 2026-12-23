"""Exact cell-incidence and assignment tests for the three readings."""

from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product


def labels(n):
    def link(l, b, j):
        if j != 2 and l < n:
            return ("step", l, b)
        if j == 2 and l:
            return ("step", l - 1, 1 - b)
        return ("end", l, j)

    return {z: ((l, (j + 1 - b) % 3), (l, (j + 2 - 2 * b) % 3), link(l, b, j))
            for z in product(range(n + 1), range(2), range(3)) for l, b, j in [z]}


def rank(rows):
    basis = {}
    for row in rows:
        v = list(map(Fraction, row))
        for i, x in enumerate(v):
            if x:
                if i not in basis:
                    basis[i] = [z / x for z in v]
                    break
                v[:] = [z - x * y for z, y in zip(v, basis[i])]
    return len(basis)


def inspect(n):
    table = labels(n)
    rows = []
    for i in range(3):
        for u in set(t[i] for t in table.values()):
            rows.append([int(t[i] == u) for t in table.values()])
    assert {sum(row) for row in rows} <= {2, 3}
    assert rank(rows) == len(table) - 1
    assert all(len(set(zip(*[r for i, r in enumerate(zip(*table.values())) if i != j])))
               == len(table) for j in range(3))
    for k in range(n + 1):
        p = [(-1) ** b * 2 ** (l - k) if l >= k else 0 for l, b, _ in table]
        defects = [sum(a * x for a, x in zip(row, p)) for row in rows]
        m = 3 * (2 ** (n - k + 1) - 1)
        assert sum(abs(x) for x in p) == 2 * m
        assert sorted(x for x in defects if x) == ([-1, 1] if k else [])


def assignments(n):
    table = labels(n)
    rates = {(x, y): sum(i == j for i, j in zip(a, b))
             for x, a in table.items() for y, b in table.items()}
    for m in range(1, 4):
        laws = list(combinations_with_replacement(table, m))
        private = [[Counter(table[x][i] for x in a) for i in range(3)] for a in laws]
        peak = count = 0
        for i, a in enumerate(laws):
            for j in range(i, len(laws)):
                score = sum(sum((u & v).values()) for u, v in zip(private[i], private[j]))
                score -= max(sum(rates[x, y] for x, y in zip(a, order))
                             for order in permutations(laws[j]))
                assert score <= 2 * m and (score < 2 * m or m % (3 * (2 ** (n+1)-1)) == 0)
                if score > peak:
                    peak, count = score, 1
                elif score == peak:
                    count += 1
        print("layers", n+1, "m", m, "max", Fraction(peak, m), "pairs at max", count)
        if m == 3:
            assert peak == (6 if n == 0 else 5)


if __name__ == "__main__":
    for n in range(21):
        inspect(n)
    print("verified exact ranks and all cutoffs through 21 layers")
    for n in range(3):
        assignments(n)
