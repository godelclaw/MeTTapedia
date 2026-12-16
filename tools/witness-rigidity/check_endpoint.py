"""Audit the inclusive ternary endpoint and search for low-degree equations.

Python 3.10+, standard library. The signed and Boolean enumerators use
different tests. Check the support rank and all pivots independently of
the centered-form proof, then compute the zero closure in the Boolean
cube by evaluating all degree-bounded monomials.
"""
from collections import Counter
from functools import lru_cache

from check_fields import order_two, order_three
from check_interpolation import coefficients
from check_small import candidates


@lru_cache(None)
def monomials(n, d):
    return tuple((s, sum(1 << x for x in range(1 << n) if x & s == s))
                 for s in range(1 << n) if s.bit_count() <= d)


def reduce_column(plus, hits, basis):
    """Eliminate F3 vectors stored as two disjoint masks for +1 and -1.

    A row kept in the basis has a leading +1 on the support. Reduction
    retains the evaluations on the entire cube, including the complement.
    """
    minus = 0
    while active := ((plus | minus) & hits):
        bit = active & -active
        if minus & bit:
            plus, minus = minus, plus
        if bit not in basis:
            basis[bit] = plus, minus
            return None
        a, b = basis[bit]
        # (plus-minus) - (a-b)
        blank = ~(plus | minus)
        other = ~(a | b)
        plus, minus = ((plus & other) | (b & blank) | (minus & a),
                       (minus & other) | (a & blank) | (plus & b))
    return plus | minus


def closures(n, hits):
    """Return one affine coordinate basis and closure sizes for degrees 1,2."""
    basis, axes, excluded = {}, 0, 0
    sizes = []
    for d in (1, 2):
        for s, col in monomials(n, d):
            if d == 2 and s.bit_count() < 2:
                continue
            row = reduce_column(col, hits, basis)
            if row is not None:
                excluded |= row
            elif d == 1:
                axes |= s
        sizes.append((1 << n) - excluded.bit_count())
    return axes, sizes


def check(table, n, m, stats):
    points = tuple(table)
    w = 3 << (m-1)
    if len(table) != w or not all(v % 3 for v in table.values()):
        raise AssertionError(("weight", table))
    v = [table.get(x, 0)*(-1)**x.bit_count() % 3 for x in range(1 << n)]
    coeff = coefficients(v, 3)
    if max(s.bit_count() for s, a in enumerate(coeff) if a) != n-m:
        raise AssertionError(("degree", table))
    axes, (linear, quadratic) = closures(n, sum(1 << x for x in points))
    r = axes.bit_count()
    if not m <= r <= m+2:
        raise AssertionError(("rank", n, m, table, axes))
    projected = {x & axes: a*(-1)**(x & axes).bit_count() % 3 for x, a in table.items()}
    if len(projected) != w:
        raise AssertionError(("collision", table, axes))
    poly = coefficients([projected.get(x & axes, 0) for x in range(1 << n)], 3)
    if max(s.bit_count() for s, a in enumerate(poly) if a) != r-m:
        raise AssertionError(("projected degree", table, axes))
    for top, a in enumerate(coeff):
        if not a or top.bit_count() != n-m:
            continue
        pivot = (1 << n) - 1 - top
        groups = Counter(x & pivot for x in points)
        if len(groups) != 1 << m or max(groups.values()) > 3:
            raise AssertionError(("fibres", n, m, table, pivot, groups))
        stats["pivots"] += 1
        stats["with triples"] += max(groups.values()) == 3
    stats["tables"] += 1
    stats["rank m+2"] += r == m+2
    stats["outside linear closure test"] += linear != w
    stats["outside quadratic closure test"] += quadratic != w
    if quadratic != w and stats["outside quadratic closure test"] == 1:
        print("First quadratic obstruction", n, m, points, linear, quadratic)


def check_all():
    stats = Counter()
    for n in range(3, 7):
        # Degree one gives no such indicator on any cube.
        for m in range(1, n-1):
            for a in candidates(n, n-m, 3 << (m-1)):
                check({x: (-1)**x.bit_count() % 3 for x in a}, n, m, stats)
    print("Indicators", dict(stats), flush=True)
    stats = Counter()
    for n, m, tables in [(4, 2, order_two(4, 6, 3)), (5, 3, order_three(3, 12))]:
        for table in tables:
            check(table, n, m, stats)
    print("Signed up to scale", dict(stats), flush=True)


if __name__ == "__main__":
    check_all()
