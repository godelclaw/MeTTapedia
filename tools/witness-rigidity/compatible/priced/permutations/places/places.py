"""Finite controls for the valuation and two-summand obstruction."""

from fractions import Fraction
from itertools import permutations, product
from math import prod


def local():
    for p in (2, 3, 5, 7, 11):
        count = 0
        for a, b, c, d in product(range(p), repeat=4):
            mixed = (a + d - b - c) % p == 0
            rank = (a * d - b * c) % p == 0
            coherent = (a == b and c == d) or (a == c and b == d)
            assert (mixed and rank) == coherent
            count += coherent
        assert count == 2 * p * p - p
        assert (any((2 * a**3) % p == 0 for a in range(1, p))) == (p == 2)
    # Equalities over a ring with zero divisors need not force a pairing.
    a, b, c, d = 0, 2, 2, 0
    assert (a + d - b - c) % 4 == (a * d - b * c) % 4 == 0 and a != b and a != c


def pole():
    # Two rank-one squares with cancelling simple poles.
    # Their sum tends to the all-ones matrix. The normalized first
    # square is constant along one direction, and need not be constant.
    for t in (Fraction(1, 3), Fraction(1, 7), Fraction(1, 11)):
        x = (1 / t, 1 / t, 2 / t, 2 / t)
        y = tuple(1 - v for v in x)
        assert x[0] * x[3] == x[1] * x[2] and y[0] * y[3] == y[1] * y[2]
        assert [x[i] + y[i] for i in range(4)] == [1] * 4
        assert [t * v for v in x] == [1, 1, 2, 2]
    # The quadratic equation alone would allow a residual vector
    # whose determinant vanishes but whose mixed difference does not.
    assert 1 * 6 == 2 * 3 and 1 + 6 != 2 + 3


def small():
    # On three letters the cubic holds but disjoint swaps are unavailable.
    # There is a genuine two-term sign expansion in characteristic seven.
    for p in permutations(range(3)):
        even = (-1) ** sum(p[i] > p[j] for i in range(3) for j in range(i + 1, 3))
        v = prod(2 if p[i] == (i + 1) % 3 else 1 for i in range(3))
        assert (3 + 5 * v - even) % 7 == 0
    print(
        "square equations, pole cancellation, zero divisors and three letters checked"
    )


if __name__ == "__main__":
    local()
    pole()
    small()
