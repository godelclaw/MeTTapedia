"""Direct checks of the affine configurations and primitive cofactor examples."""

from itertools import combinations, product
import sympy as s
from check import check


def tree(a, k):
    """Use k leaves on the left of the central edge."""
    assert 0 <= k <= a - 2
    B = s.zeros(a, a + 1)
    B[0, :] = s.ones(1, a + 1)
    B[1, 1] = B[1, 2] = 1
    for i in range(a - 2):
        B[i + 2, i + 3] = B[i + 2, 1 if i < k else 2] = 1
    return B


def check_trees():
    n = 0
    for a in range(2, 13):
        for k in range(a - 1):
            B = tree(a, k)
            actual = [abs(B[:, J].det()) for J in combinations(range(a + 1), a)]
            assert actual == [1] * a + [abs(a - 2 - 2 * k)]
            n += len(actual)
    assert n == 638
    print("tree minors", n)


def counts(d):
    """Count sets of d+2 distinct vertices in affine general position."""
    corners = list(product((0, 1), repeat=d))
    B = s.ones(1, len(corners)).col_join(s.Matrix(corners).T)
    minors = {J: int(B[:, J].det()) for J in combinations(range(B.cols), d + 1)}
    totals = [0] * 4
    for S in combinations(range(B.cols), d + 2):
        dets = [minors[J] for J in combinations(S, d + 1)]
        for t, p in enumerate([0, 2, 3, 5]):
            totals[t] += all(x % p if p else x for x in dets)
    print("cube dimension", d, "counts over Q, F2, F3, F5", totals)
    return totals


def polynomial(a, k, field):
    B = tree(a, k)
    t = s.symbols(f"t:{a}")
    A = s.Matrix(a, a + 1, lambda i, j: t[i] if i and B[i, j] else 1)
    check("endpoint", A, a, [1] * (a + 1), field)
    # Duplicate column zero in the fixed rows and add a free row.
    D = A.row_join(A[:, 0]).col_join(s.Matrix([s.symbols(f"z:{a + 2}")]))
    check("one free row", D, a, [a + 1] + [2] * a + [a + 1], field)


def main():
    check_trees()
    c = [counts(d) for d in range(1, 5)]
    assert c == [[0] * 4, [1] * 4, [8, 0, 8, 8], [1088, 448, 912, 1088]]
    for a, p in [(3, 2), (4, 3), (5, 2), (5, 3), (5, 5)]:
        k = int((a - 2) % p == 0)
        if k:
            B = tree(a, 0)
            assert B[:, 1:].det() % p == 0
        polynomial(a, k, s.GF(p))


if __name__ == "__main__":
    main()
