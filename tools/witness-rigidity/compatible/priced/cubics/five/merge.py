"""Sharp merge examples and controls for the local hypotheses."""

from fractions import Fraction as Q
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from nine import rank  # noqa: E402


def point(i):
    return 1, i, i * i


def plus(p, d):
    return tuple(x + y for x, y in zip(p, d, strict=True))


def pair(p, q):
    return tuple(x * y for x in p for y in q)


def check(pairs, groups, weights):
    # Work with columns. A mask splits the code iff the ranks on its
    # two parts add up to the rank of the whole code.
    cols = [pair(x, y) for x, y in pairs]
    sites = set(range(len(cols)))

    def dim(s):
        return rank([cols[i] for i in s])

    d = rank(cols)
    for i in range(1, 1 << (len(cols) - 1)):
        s = {k for k in sites if (i >> k) & 1}
        assert dim(s) + dim(sites - s) > d
    u = sites - set().union(*groups)
    assert all(rank([pairs[i][j] for i in u]) == 3 for j in (0, 1))
    flags = []
    for group in groups:
        s = set(group)
        assert s and s <= sites and all(weights[i] for i in s)
        val = [sum(weights[i] * cols[i][j] for i in s) for j in range(9)]
        outer = rank([val[j : j + 3] for j in range(0, 9, 3)])
        outside = [cols[i] for i in sites - s]
        merged = rank([*outside, val])
        # Exact kernel containment means that the rank drops by |s|-1.
        flags.append((merged + len(s) - 1 == d, outer))
    cost = 6 + sum(len(s) - 1 for s in groups)
    return flags, cost, d + 1


def examples():
    def base(n):
        return [(point(i), point(i)) for i in range(n)]

    def spread(t, vs):
        p = point(t)
        return [(plus(p, v), p) for v in vs]

    pair_delta = [(0, 0, 1), (0, 0, -1)]
    triple_delta = [(0, 1, 0), (0, 0, 1), (0, -1, -1)]
    two = base(5) + spread(5, pair_delta) + spread(6, pair_delta)
    assert check(two, [(5, 6), (7, 8)], [1] * 9) == ([(True, 1)] * 2, 8, 8)
    three = base(5) + spread(5, triple_delta)
    assert check(three, [(5, 6, 7)], [1] * 8) == ([(True, 1)], 8, 8)
    # Duplicate columns give a pure sum but the kernel is absent.
    same = base(6) + base(6)[-1:]
    assert check(same, [(5, 6)], [1] * 7) == ([(False, 1)], 7, 6)
    # Lagrange weights give the kernel but the two-point sum has rank two.
    w = [Q(1, prod(i - j for j in range(6) if j != i)) for i in range(6)]
    assert check(base(6), [(4, 5)], w) == ([(True, 2)], 7, 6)
    print("two pairs and one triple sharp at 8, missing kernel or purity gives 7 > 6")


if __name__ == "__main__":
    examples()
