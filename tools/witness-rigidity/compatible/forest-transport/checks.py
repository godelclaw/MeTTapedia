"""Direct assignment and graph checks for pair partitions. Integer arithmetic only."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations


def readings(n, offsets):
    return [tuple((x - b * i) % n for i in offsets)
            for b in (0, 1) for x in range(n)]


def score(labels, a, b):
    k = len(labels[0])
    private = sum(sum((Counter(labels[x][i] for x in a) &
                       Counter(labels[y][i] for y in b)).values()) for i in range(k))
    rates = {(x, y): sum(i == j for i, j in zip(labels[x], labels[y])) for x in a for y in b}
    common = max(sum(rates[x, y] for x, y in zip(a, order)) for order in permutations(b))
    return private - common


def weighted():
    labels = readings(3, (0, 1, 2))
    count = 0
    full = 0
    for n in range(1, 5):
        laws = list(combinations_with_replacement(range(6), n))
        for i, a in enumerate(laws):
            for b in laws[i:]:
                v = score(labels, a, b)
                diff = Counter(a) - Counter(b)
                remaining = Counter(b) - Counter(a)
                if diff:
                    assert v == score(labels, tuple(diff.elements()), tuple(remaining.elements()))
                else:
                    assert v == 0
                perfect = all(Counter(labels[x][i] for x in a) == Counter(labels[y][i] for y in b)
                              for i in range(3))
                assert (v == 2 * n) == (perfect and set(a).isdisjoint(b))
                full += int(v == 2 * n)
                count += 1
    print("weighted pairs", count, "maximizers", full)


def heawood():
    labels = readings(7, (0, 1, 3))
    assert len(set(labels)) == 14
    assert all(set(Counter(values).values()) == {2} for values in zip(*labels))
    nbr = [{j for j, t in enumerate(labels) if j != i and any(
        x == y for x, y in zip(s, t))} for i, s in enumerate(labels)]
    assert all(len(s) == 3 for s in nbr)
    assert all(len(a & b) <= 1 for a, b in combinations(nbr, 2))
    for m in range(1, 4):
        laws = list(combinations(range(14), m))
        peak = max(score(labels, a, b) for i, a in enumerate(laws) for b in laws[i:])
        if m < 3:
            assert 3 * peak <= 2 * (2 * m - 1)
        print("Heawood", m, "peak numerator", peak, "denominator", m)
    assert score(labels, tuple(range(7)), tuple(range(7, 14))) == 14


if __name__ == "__main__":
    weighted()
    heawood()
