"""Exact controls for the asymptotic row obstruction. No real logarithms needed."""

from fractions import Fraction as Q
from math import isqrt


def test(a, scale):
    # q=2^e, n=q^(a*q), w=n/q, m=c*q^2. The parameters a and c are dyadic.
    # Choose the last point strictly below the positive root on the chosen mesh.
    rad = scale**2 * (1 + 4*a*a)
    assert rad.denominator == 1
    c = Q(scale + isqrt(rad.numerator - 1), 2*scale)
    above = c + Q(1, 2*scale)
    assert c*c < c + a*a and above*above >= above + a*a
    if c < 1:
        return 0, 0
    for j in range(2, 128):
        p = 2**j
        z = Q(1, p)
        b = a - z
        if b >= 0 and (1-z)*(1-2*z)**2*c + (1-3*z)**2*b*b > c*c:
            break
    else:
        raise AssertionError((a, c))
    assert 0 < b < a
    # Charge for short residuals. Use an upper bound on the number of bits for
    # R. The binomial sum costs at most q^(b*q) times 2^(2*c*q).
    for i in range(1, 128):
        e = 2**i
        if e < max(x.denominator.bit_length() for x in [a, b, c]):
            continue
        t = 2*e + c.numerator.bit_length()
        r = 4*p*(2*t+1)**4
        if 2*j + p*c*r.bit_length() + b*e + 2*c <= a*e:
            break
    else:
        raise AssertionError((a, c, p))
    # d=p*c*q, l=b*q. Verify that even the unrounded finite inequality fails.
    retained = 1 - c/(p*c) - z
    charged = (1-z)*c*retained**2 + (b*(retained-z))**2
    assert charged > c*c
    # Increasing the budget to the first point on or above the curve removes
    # the contradiction, even if all losses except the intersection term vanish.
    assert (1-z)*above + a*a <= above*above
    return j, i


if __name__ == "__main__":
    results = [test(Q(j, 16), 2**i) for j in range(1, 129) for i in (4, 8, 12, 16, 24)]
    print(len(results), "thresholds", sum(p != 0 for p, _ in results), "joint tests")
    print("largest log2 p and log2 e", *(max(x) for x in zip(*results)))
