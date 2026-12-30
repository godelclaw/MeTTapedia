"""Evaluate the count inequalities directly, including both ends of the scan."""

from fractions import Fraction
from math import isqrt


def next_prime(n):
    p = n + 1
    while any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        p += 1
    return p


def counts(b, p):
    ell = b.bit_length()
    q = 2**ell
    assert b < q <= 2*b and 3 < p and q < p
    w = 4*p**9
    m = p*w
    k = (q + 2)*w
    length = b + ell + m + b
    states = (b + ell + m)*q*p*p + b + 2
    lower = max(m - 2*k, 0)*(p - 1)*p*2**(b + ell)
    return length, states, lower


def main():
    tests = 0
    for b in range(1, 257):
        q = 1 << b.bit_length()
        for s in (1, 2, 3, 10, 100, 1000):
            p = next_prime(s*(2*q + 6))
            c = s*(8*b + 12)
            length, states, lower = counts(b, p)
            assert p <= c and length <= 8*c**10 and states <= 8*c**13
            share = Fraction(lower, states*2**b)
            assert Fraction(s - 1, s) <= share < 1
            if (b, s) == (8, 100):
                print("b = 8, s = 100, p =", p)
                print(length, "sites,", states, "physical states")
                print("lower bound on ratio / 256 =", f"{float(share):.8f}")
            tests += 1
    # Distinct addresses alone do not ensure even one protected layer.
    assert counts(3, 7)[2] == 0
    # At p = 13 there is one block of layers but its fraction is small.
    _, states, lower = counts(3, 13)
    assert 0 < 2*lower < 2**3*states
    print(tests, "parameter choices, two small-prime controls")


if __name__ == "__main__":
    main()
