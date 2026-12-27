"""Direct polynomial gcd, coefficient rank and support controls for laminar minors."""

from collections import Counter
from functools import reduce
from itertools import combinations
from math import factorial
import sympy as s
from sympy.polys.matrices import DomainMatrix


def minors(A):
    return [
        s.expand(A[:, J].det(method="berkowitz"))
        for J in combinations(range(A.cols), A.rows)
    ]


def reduce_minors(A, domain):
    symbols = sorted(A.free_symbols, key=str)
    P = [s.Poly(p, *symbols, domain=domain) for p in minors(A)]
    g = reduce(s.gcd, P).monic()
    assert g
    H = [p.exquo(g) for p in P]
    assert reduce(s.gcd, H).is_one
    return g, H


def check(label, A, dim, expected, domain=s.QQ):
    # Cofactor signs and order act by an invertible signed permutation.
    assert A.cols == A.rows + 1
    g, H = reduce_minors(A, domain)
    support = set().union(*(h.as_dict() for h in H))
    rows = [[domain.convert(h.coeff_monomial(m)) for h in H] for m in support]
    a = A.cols - len(DomainMatrix(rows, (len(rows), A.cols), domain).rref()[1])
    counts = [len(h.as_dict()) for h in reversed(H)]
    assert a == dim and counts == expected, (a, counts, g)
    assert factorial(a) * max(counts) <= factorial(A.rows)
    print(label, domain, "constant relations", a, "support", counts)
    return g.as_expr()


def wide(label, A, dim, profile, domain=s.QQ):
    # Collect coefficient equations of the determinants obtained by
    # adjoining an arbitrary constant row on each (r+1)-column set.
    g, H = reduce_minors(A, domain)
    p = dict(zip(combinations(range(A.cols), A.rows), H))
    rows = []
    for J in combinations(range(A.cols), A.rows + 1):
        block = {j: p[tuple(k for k in J if k != j)] for j in J}
        for m in set().union(*(h.as_dict() for h in block.values())):
            eq = [domain.zero] * A.cols
            for i, j in enumerate(J):
                eq[j] = domain.convert((-1) ** i * block[j].coeff_monomial(m))
            rows.append(eq)
    a = A.cols - len(DomainMatrix(rows, (len(rows), A.cols), domain).rref()[1])
    counts = Counter(len(h.as_dict()) for h in H)
    assert a == dim and counts == profile, (a, counts, g)
    assert factorial(a) * max(counts) <= factorial(A.rows)
    print(
        label,
        domain,
        "constant relations",
        a,
        "histogram",
        dict(sorted(counts.items())),
    )
    return g.as_expr()


def main():
    a, b, c, d = s.symbols("a b c d")
    e = s.symbols("e:5")
    f = s.symbols("f:5")
    A = s.Matrix([[a, a, b, b, b], [c, c, d, d, d], e, f])
    B = s.Matrix([e, f, [1, 1, 0, 0, 0], [0, 0, 1, 1, 1]])
    assert all(
        s.expand(p - (a * d - b * c) * h) == 0 for p, h in zip(minors(A), minors(B))
    )
    for field in [s.QQ, s.GF(2), s.GF(5)]:
        check("two blocks", A, 2, [6, 6, 8, 8, 8], field)

    x, y, z, w, u, v = s.symbols("x y z w u v")
    nested = u * v * s.Matrix([[x, x, 1], [x * y, x * z, w]])
    assert check("nested with equal roots", nested, 0, [2, 2, 2]) == u**2 * v**2 * x
    check("zero minor", s.Matrix([[1, 1, x], [y, y, z]]), 2, [1, 1, 0])
    check(
        "square",
        s.Matrix([[1] * 5, [1, 1, x, x, 1], [1, y, 1, y, 1], e]),
        3,
        [4, 2, 2, 2, 4],
    )
    check("generic", s.Matrix(3, 4, s.symbols("t:12")), 0, [6] * 4)

    # The first three columns alone have an extra constant relation and gcd.
    Y = s.Matrix([[x, x, x, 1], e[:4]])
    assert check("restricted", Y[:, :3], 1, [2] * 3) == x
    assert wide("all columns", Y, 0, {2: 6}) == 1
    assert wide("single basis row", s.Matrix([[1] * 5, e, f]), 1, {6: 10}) == 1
    t = s.symbols("t:6")
    Z = s.Matrix([[a, a, a, b, b, b], [c, c, c, d, d, d], t])
    for domain in [s.QQ, s.GF(2), s.GF(5)]:
        wide("three plus three", Z, 2, {0: 2, 2: 18}, domain)
    Q = s.Matrix([[1] * 6, [1, 1, x, x, 1, x], [1, y, 1, y, 1, y], t])
    wide("two duplicate pairs", Q, 3, {0: 1, 2: 10, 4: 4})

    # A variable changing two independent directions can divide all
    # determinants even in the absence of constant relations.
    C = s.Matrix([[x, 0, 1], [0, x, y]])
    assert check("two directions", C, 0, [1] * 3) == x
    # A sparse numerator can have a much denser quotient.
    assert len(s.Poly(x**17 - 1, x).exquo(s.Poly(x - 1, x)).terms()) == 17


if __name__ == "__main__":
    main()
