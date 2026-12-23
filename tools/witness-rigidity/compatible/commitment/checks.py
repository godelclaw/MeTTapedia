"""Independent finite tests for committing before the observer is known."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from math import lcm


def price(k, n):
    """Integer prices in units of 1/lcm(1,...,k)."""
    unit = lcm(*range(1, k+1))
    cost = {}
    for x in range(n):
        for y in range(n):
            miss = [int(y != (x+1) % n)] + [int(y != x)] * (k-1)
            assert sum(miss) > 0
            c = [m * (unit // sum(miss)) for m in miss]
            assert sum(c) == unit
            cost[x, y] = c
    return unit, cost


def assignment(k, cost, a, b):
    # The common price is constant, so the loss equals the sum of private minima.
    best = [None] * k
    for b1 in set(permutations(b)):
        cols = zip(*(cost[x, y] for x, y in zip(a, b1)))
        for i, col in enumerate(cols):
            v = sum(col)
            if best[i] is None or v < best[i]:
                best[i] = v
    return sum(best)


def rings():
    checked = 0
    for k in (2, 3, 5, 11):
        for n in range(3, 7):
            unit, cost = price(k, n)
            full = tuple(range(n))
            assert assignment(k, cost, full, full) == 0
            assert assignment(k, cost, full[:-1], full[:-1]) * k == unit
            max_length = min(4, n)
            for m in range(1, max_length+1):
                shortest = None
                lists = list(combinations_with_replacement(range(n), m))
                for a in lists:
                    for b in lists:
                        loss = assignment(k, cost, a, b)
                        checked += 1
                        if loss == 0:
                            assert a == b == full
                        elif shortest is None or loss < shortest:
                            shortest = loss
                if m == n-1:
                    assert shortest * k == unit
                if m < n:
                    assert shortest * k >= unit
    print(checked, "cycle assignment checks")


def classify():
    # k = 2. Compare all unweighted pairs of subsets on a 4 by 3 space.
    # An essential pair is isolated by its own two alternating matchings.
    def subsets(n, m):
        return list(combinations(range(n), m))

    tests = [(a, b) for m in (1, 2, 3) for a in subsets(4, m) for b in subsets(3, m)]
    counts = Counter()
    for a, b in tests:
        if len(a) == 1:
            continue
        prices = {}
        edges = (set(zip(a, b)), set(zip(a, b[1:] + b[:1])))
        for x in range(4):
            for y in range(3):
                miss = [int((x, y) not in e) for e in edges]
                prices[x, y] = [2*m//sum(miss) for m in miss]
        assert [(u, v) for u, v in tests if assignment(2, prices, u, v) == 0] == [(a, b)]
        counts[len(a)] += 1
    assert counts == {2: 18, 3: 4}
    print(sum(counts.values()), "distinct unique maximizers on 4 by 3 states")


if __name__ == "__main__":
    classify()
    rings()
