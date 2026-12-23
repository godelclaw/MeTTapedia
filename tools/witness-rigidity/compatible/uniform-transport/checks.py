"""Cross-check uniform extraction and finite-window error using integer assignments."""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from random import Random


def compare(c, d, e, tables):
    def score(a, b):
        def opt(t):
            return min(sum(u * v for u, v in zip(t, z)) for z in tables[a, b])

        return Fraction(opt(c) - opt(d) - opt(e), len(a))

    return score


def shipments(nx, ny, bound):
    return {(a, b): frozenset(tuple(sum(x == i and y == j for x, y in zip(a, order))
                                     for i in range(nx) for j in range(ny))
                              for order in set(permutations(b)))
            for n in range(1, bound + 1)
            for a in combinations_with_replacement(range(nx), n)
            for b in combinations_with_replacement(range(ny), n)}


def verify(nx, ny, triples):
    tables = shipments(nx, ny, 4)
    uniform = [(a, b) for a, b in tables if len(a) == len(set(a)) == len(set(b))]
    count = 0
    for c, d, e in triples:
        score = compare(c, d, e, tables)
        tests = {(a, b): score(a, b) for a, b in uniform}
        worst = max(tests.values())
        swing = max(e[i] - e[j] for i in range(len(e)) for j in range(len(e))
                    if i % ny == j % ny)
        for m in range(1, min(nx, ny) + 1):
            small = max(v for (a, b), v in tests.items() if len(a) <= m)
            assert worst - small <= Fraction(swing, m)
        for a, b in tables:
            if nx == 4 and len(a) < 4:
                continue
            v = score(a, b)
            assert any(u >= v and set(x) <= set(a) and set(y) <= set(b)
                       for (x, y), u in tests.items())
            count += 1
    return count


def cycles():
    cases = 0
    for n in range(2, 6):
        labels = [(i, (i + bit) % n) for i in range(n) for bit in (0, 1)]
        for m in range(1, n + 1):
            sets = list(combinations(labels, m))
            peak = -1
            for i, a in enumerate(sets):
                for b in sets[:i + 1]:
                    # Overlapping subsets can be cancelled for all three metrics.
                    left, right = set(a) - set(b), set(b) - set(a)
                    ac = [sum(x[j] == y[j] for x, y in zip(left, order))
                          for order in permutations(right) for j in (0, 1)]
                    value = max(ac[::2]) + max(ac[1::2]) - max(
                        u + v for u, v in zip(ac[::2], ac[1::2]))
                    peak = max(peak, value)
                    cases += 1
            assert peak == m - int(m < n)
    return cases


if __name__ == "__main__":
    bits = tuple(product(range(2), repeat=6))
    print("binary penalty comparisons", verify(2, 3, (
        (tuple(x + y for x, y in zip(d, e)), d, e) for d in bits for e in bits)))
    random = Random(53)
    print("signed table comparisons", verify(4, 4, (
        tuple(tuple(random.randint(-6, 6) for _ in range(16)) for _ in range(3))
        for _ in range(24))))
    print("cycle comparisons", cycles())
