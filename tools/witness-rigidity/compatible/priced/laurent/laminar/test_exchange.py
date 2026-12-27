"""Rigidity tests for every family of distinct nonempty laminar rectangles
on two by three and two by four boards.
"""

from collections import Counter
from itertools import combinations
from math import factorial
import sympy as s
from test_profile import audit, rank
from check import reduce_minors


def rectangles(n):
    return [
        frozenset(
            i * n + j
            for i in range(2)
            for j in range(n)
            if (a >> i) & 1 and (b >> j) & 1
        )
        for a in range(1, 4)
        for b in range(1, 1 << n)
    ]


def families(options, n):
    # Base three prevents carries in every product of two cells.
    x = [0] * (2 * n)

    def visit(options, family, power):
        yield family, x
        for i, z in enumerate(options):
            rest = [b for b in options[i + 1 :] if z <= b or b <= z or z.isdisjoint(b)]
            for k in z:
                x[k] += power
            yield from visit(rest, family + (z,), 3 * power)
            for k in z:
                x[k] -= power

    yield from visit(options, (), 1)


def pattern(n, x, pairs, triples):
    # Equal column ratios are exactly the pairs with zero determinant.
    directions = len({x[i] - x[n + i] for i in range(n)})
    if directions == 1:
        return None
    supports = tuple(
        0 if x[i] + x[n + j] == x[j] + x[n + i] else min(directions - 1, 2)
        for i, j in pairs
    )
    rows = set()
    for triple in triples:
        block = {}
        for i, l, r in triple:
            p = x[l] + x[n + r]
            q = x[r] + x[n + l]
            if p == q:
                continue
            block.setdefault(p, [0] * n)[i] = 1
            block.setdefault(q, [0] * n)[i] = -1
        rows.update(tuple(v) for v in block.values())
    return supports, tuple(sorted(rows))


def inspect(n, pairs, pattern, d):
    sizes, rows = pattern
    eq = [[d.convert(x) for x in row] for row in rows]
    cols = range(n)
    a = n - rank(eq, cols, d)
    ones = all(sum(row, d.zero) == d.zero for row in eq)
    bases = [
        set(x)
        for x in combinations(cols, a)
        if rank(eq, [k for k in cols if k not in x], d) == n - a
    ]
    assert bases
    equal = True
    for pair, size in zip(pairs, sizes):
        J = set(pair)
        choices = [x for x in bases if x <= J]
        bound = factorial(2 - a) * len(choices)
        assert size <= bound
        if size != bound:
            equal = False
        elif not ones:
            # At equality the projection of the constant space onto J
            # vanishes off every basis in J. An index is used somewhere
            # by a row iff some global column basis contains it.
            for x in choices:
                assert all(J.intersection(y) <= x for y in bases)
    if a == 2:
        assert ones
    if equal and not ones:
        assert a < 2 and len(bases) == 1
    return a, ones, equal


def symbolic(family, n):
    variables = s.symbols(f"z:{len(family)}")
    return s.Matrix(
        2,
        n,
        lambda i, j: s.prod(v for v, R in zip(variables, family) if i * n + j in R),
    )


def census(n):
    pairs = list(combinations(range(n), 2))
    triples = [
        [(i, j, k), (j, k, i), (k, i, j)] for i, j, k in combinations(range(n), 3)
    ]
    reps = {}
    singular = 0
    for family, x in families(rectangles(n), n):
        key = pattern(n, x, pairs, triples)
        if key is None:
            singular += 1
        else:
            reps.setdefault(key, [0, family])[0] += 1
    print(
        n,
        singular,
        "singular,",
        sum(v[0] for v in reps.values()),
        "full rank,",
        len(reps),
        "patterns",
    )
    for d in [s.QQ, s.GF(2), s.GF(3), s.GF(5)]:
        counts = Counter()
        for key, (amount, fam) in reps.items():
            group = inspect(n, pairs, key, d)
            counts[group] += amount
            # Independently check the gcd calculation on a representative
            # of every nonzero coefficient pattern.
            _, P = reduce_minors(symbolic(fam, n), d)
            assert key[0] == tuple(len(p.as_dict()) for p in P)
        misses = sum(c for (_, _, ok), c in counts.items() if not ok)
        assert (singular, sum(counts.values()), len(reps), misses) == {
            3: (70, 15546, 27, 0),
            4: (838, 2255034, 605, 144072),
        }[n]
        print(d, dict(sorted(counts.items())))


def copies(a, b, n):
    free = s.Matrix(b, n, s.symbols(f"x:{b * n}"))
    fixed = s.Matrix(a, n, lambda i, j: 1 if i == j else free[0, j])
    return fixed.col_join(free)


def main():
    for n in (3, 4):
        census(n)
    for d in [s.QQ, s.GF(2), s.GF(3), s.GF(5)]:
        for a, b, n in [(1, 1, 3), (1, 2, 5), (2, 1, 5), (2, 2, 6)]:
            _, bases = audit("copied anchor", copies(a, b, n), d, a, False)
            assert bases == 1


if __name__ == "__main__":
    main()
