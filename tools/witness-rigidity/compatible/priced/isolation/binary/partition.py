"""Direct spin sums, with no floating point or graph libraries."""

from fractions import Fraction
from itertools import product
from math import comb

Z = Fraction(7, 8)


def moment(degree, power):
    return sum(comb(degree, k)*(1 + Z**k)**power
               for k in range(degree + 1))/2**degree


def test_stars():
    for k in range(101):
        assert (1 + Z**k)**100 <= 64 + Fraction(2**100, 16**k)
    assert 2*Z**5 > 1
    assert moment(100, 100) < 4
    assert 64 + Fraction(17, 16)**100 < 512
    # The unnormalized moment gets large if centers have too few neighbors.
    assert moment(90, 100) > 512


def check(rows):
    n = len(rows)
    d = max([row.bit_count() for row in rows] +
            [sum(row >> i & 1 for row in rows) for i in range(n)])
    direct = conditioned = 0
    for left in range(2**n):
        k = [(row & left).bit_count() for row in rows]
        for right in range(2**n):
            direct += Z**sum(v for j, v in enumerate(k) if right >> j & 1)
        p = 1
        for v in k:
            p *= 1 + Z**v
        conditioned += p
    assert conditioned == direct
    if not d:
        return
    rhs = 2**(n*d)
    for row in rows:
        rhs *= moment(row.bit_count(), d)
    assert direct**d <= rhs
    if all(row == 2**n - 1 for row in rows):
        assert direct**d == rhs


def main():
    test_stars()
    for rows in product(range(8), repeat=3):
        check(rows)
    print("101 star counts, two exact moments, 512 bipartite graphs")


if __name__ == "__main__":
    main()
