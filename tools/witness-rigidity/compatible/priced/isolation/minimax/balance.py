"""Cross-check a simultaneous saddle by deletion, convolution and dual averaging."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb


def cover(sizes):
    """Count onto subsets of every size by multiplying ordinary polynomials."""
    coeff = [1]
    for m in sizes:
        new = [0] * (len(coeff) + m)
        for i, c in enumerate(coeff):
            for j in range(1, m + 1):
                new[i + j] += c * comb(m, j)
        coeff = new
    return coeff


def rows(sizes):
    n = sum(sizes)
    return [Fraction(0)] + [k * (1 - Fraction(c, comb(n, k - 1)))
                            for k, c in enumerate(cover(sizes)[:-1], 1)]


def check(n, q):
    groups = [[] for _ in range(n + 1)]
    for mask in range(2 ** n):
        s = tuple(i for i in range(n) if mask >> i & 1)
        groups[len(s)].append((mask, s))
    saddle = rows([n // q + (i < n % q) for i in range(q)])
    pivot = saddle.index(max(saddle))
    balanced_hits = Counter()
    mix = Counter()
    weight = maps = balanced = deletions = 0
    for rank, f in enumerate(product(range(q), repeat=n), 1):
        maps += 1
        sizes = [f.count(i) for i in range(q)]
        predicted = rows(sizes)
        even = max(sizes) - min(sizes) <= 1
        balanced += even
        # A nonexchangeable law permits highly biased columns.
        mass = (rank * rank + f.count(0)) % 17
        weight += mass
        for k, group in enumerate(groups):
            total = 0
            for mask, s in group:
                misses = sum(len({f[i] for i in s if i != d}) < q for d in s)
                deletions += k
                total += misses
                if even:
                    balanced_hits[mask] += misses
                if k == pivot:
                    mix[mask] += mass * misses
            assert Fraction(total, len(group)) == predicted[k] >= saddle[k]
    for k, group in enumerate(groups):
        assert all(Fraction(balanced_hits[m], balanced) == saddle[k] for m, _ in group)
    assert Fraction(sum(mix.values()), weight * len(mix)) >= max(saddle)
    return maps, deletions, max(saddle)


if __name__ == "__main__":
    results = [check(n, q) for n in range(7) for q in range(1, 5)]
    print(len(results), "universes and alphabets,", sum(x[0] for x in results),
          "maps,", sum(x[1] for x in results), "deletions")
    print("M = 6:", [str(x[-1]) for x in results[-4:]])
    # An unbalanced partition need not lose at the worst size, or at every size.
    assert rows([1, 3]) != rows([2, 2])
    assert max(rows([1, 3])) == max(rows([2, 2]))
    # A fractional case with a worst size strictly larger than q.
    sizes = [2] * 5
    x = rows(sizes)
    assert max(x) == x[6] == Fraction(110, 21)
    f = [i // 2 for i in range(10)]
    raw = Counter()
    for mask in range(1024):
        s = tuple(i for i in range(10) if mask >> i & 1)
        raw[len(s)] += sum(len({f[i] for i in s if i != d}) < 5 for d in s)
    assert all(raw[k] == c * comb(10, k) for k, c in enumerate(x))
