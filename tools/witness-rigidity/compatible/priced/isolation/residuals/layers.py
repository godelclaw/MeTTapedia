"""Evaluate the shared gates and local counts on small graph predicates."""

from collections import Counter
from functools import cache
from itertools import product


@cache
def fix(f, i, d):
    return tuple(f[x & ~(1 << i) | (d << i)] for x in range(len(f)))


@cache
def support(f):
    return {i for i in range(len(f).bit_length() - 1) if fix(f, i, 0) != fix(f, i, 1)}


def gates(f, last):
    @cache
    def emit(g):
        active = support(g)
        if not active:
            assert len(set(g)) == 1
            return g
        i = (max if last else min)(active)
        arms = []
        for d in [0, 1]:
            child = fix(g, i, d)
            assert support(child) <= active - {i}
            arms.append(tuple(bit and (x >> i) & 1 == d
                              for x, bit in enumerate(emit(child))))
        return tuple(a or b for a, b in zip(*arms))

    assert emit(f) == f
    return emit.cache_info().currsize


def gap():
    # Complete bipartite graph on four sites, at most one marked edge.
    edges = list(product([0, 1], [2, 3]))
    marks = [sum((x >> i) & (x >> j) & 1 for i, j in edges) for x in range(16)]
    gray = {x: j for j, x in enumerate(x for x, c in enumerate(marks) if c == 1)}
    counts = Counter()
    for b in product([False, True], repeat=len(gray)):
        f = tuple(b[gray[x]] if x in gray else c == 0 for x, c in enumerate(marks))
        for order in [False, True]:
            counts[gates(f, order)] += 1
    print("bank size to number of tests and orders", sorted(counts.items()))


def local():
    # On a matching, first scan all left bits, ignoring the answers, then
    # test edges one at a time. At the join there is one residual per left word.
    for n in range(1, 10):
        words = range(2 ** n)
        residuals = {tuple(x & y == 0 for y in words) for x in words}
        assert len(residuals) == 2 ** n
        assert all(any((x & y) == 0 for y in words) for x in words)
        assert all(any(x >> i & 1 and (x & y) == 0 for x in words for y in words)
                   for i in range(n))
        # Testing matched pairs in turn avoids that large bank.
        if n <= 5:
            f = tuple(all((x >> (2*i)) & 3 != 3 for i in range(n))
                      for x in range(4 ** n))
            assert gates(f, False) == 2*n + 2
    print("largest shared state in the matching control", len(residuals))


if __name__ == "__main__":
    gap()
    local()
