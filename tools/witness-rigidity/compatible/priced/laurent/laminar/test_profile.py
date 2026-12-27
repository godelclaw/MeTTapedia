"""Recover the column bases directly from polynomial coefficient equations."""

from collections import Counter
from itertools import combinations
from math import factorial
import sympy as s
from sympy.polys.matrices import DomainMatrix
from check import reduce_minors


def equations(H, r, n, domain):
    # A row w is constant in the fraction-field span precisely if appending
    # w gives the zero polynomial on every set of r+1 columns.
    rows = []
    for T in combinations(range(n), r + 1):
        block = [H[T[:i] + T[i + 1 :]] for i in range(len(T))]
        for m in set().union(*(h.as_dict() for h in block)):
            row = [domain.zero] * n
            for i, k in enumerate(T):
                row[k] = domain.convert((-1) ** i * block[i].coeff_monomial(m))
            rows.append(row)
    return rows


def rank(rows, columns, domain):
    data = [[row[k] for k in columns] for row in rows]
    return len(DomainMatrix(data, (len(data), len(columns)), domain).rref()[1])


def audit(name, A, domain, a, ones=True, misses=0):
    r, n = A.shape
    cols = range(n)
    g, minors = reduce_minors(A, domain)
    H = dict(zip(combinations(cols, r), minors))
    rows = equations(H, r, n, domain)
    assert a == n - rank(rows, cols, domain)
    assert all(sum(row, domain.zero) == domain.zero for row in rows) == ones
    # The nullspace projects injectively onto X iff the equations restricted
    # to the complement have full column rank.
    bases = []
    for X in combinations(cols, a):
        rest = [k for k in cols if k not in X]
        if rank(rows, rest, domain) == len(rest):
            bases.append(set(X))
    counts = Counter()
    for J, h in H.items():
        limit = factorial(r - a) * sum(x.issubset(J) for x in bases)
        size = len(h.as_dict())
        assert size <= limit
        counts[size, limit] += 1
    assert sum(c for (m, t), c in counts.items() if m < t) == misses
    print(
        name, domain, len(bases), "bases, (actual, bound)", dict(sorted(counts.items()))
    )
    return g, len(bases)


def encode(points, b):
    # Points are the columns below the all-ones row.
    D = s.Matrix([[1] * len(points), *zip(*points)])
    n = D.cols
    x = s.symbols(f"x:{D.rows}")
    A = s.Matrix(D.rows, n, lambda i, j: 1 if D[i, j] else x[i])
    return A.col_join(s.Matrix(b, n, s.symbols(f"y:{n * b}")))


def main():
    x, y, z, t = s.symbols("x y z t")
    p3 = [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0), (0, 0, 1), (1, 1, 1)]
    p4 = [
        (0, 0, 0, 0),
        *(tuple(int(i != j) for i in range(4)) for j in range(4)),
        (1, 0, 0, 0),
        (0, 1, 0, 0),
    ]
    answers = []
    for d in [s.QQ, s.GF(2), s.GF(3), s.GF(5)]:
        audit(
            "two pairs",
            encode([(0, 0), (1, 0), (0, 1), (1, 1), (0, 0), (1, 1)], 1),
            d,
            3,
        )
        audit("coloop", encode([(1,), (0,), (0,), (0,), (0,)], 1), d, 2)
        audit(
            "coincident free entries",
            s.Matrix([[1, 1, 1, 1], [x, x, y, z]]),
            d,
            1,
            misses=1,
        )
        audit(
            "no ones in the span",
            s.Matrix([[x, x, z, t], [y, y, z, t]]),
            d,
            1,
            False,
            1,
        )
        _, n3 = audit("even simplex", encode(p3, 1), d, 4)
        _, n4 = audit("volume three", encode(p4, 0), d, 5)
        answers.append((n3, n4))
    assert answers == [(13, 18), (12, 12), (13, 17), (13, 18)]


if __name__ == "__main__":
    main()
