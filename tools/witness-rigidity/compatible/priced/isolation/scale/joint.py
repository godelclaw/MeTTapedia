"""Exact coefficient checks on both sides of the crossover. No floating point."""
from fractions import Fraction as Q
from math import isqrt


def test(a, scale):
    rad = scale**2*(1+4*a*a)
    assert rad.denominator == 1
    goal = Q(scale+isqrt(rad.numerator)+1, 2*scale)
    below = goal - Q(1, scale)
    assert below*below < below+a*a and goal*goal > goal+a*a
    # Round up the target outer fraction by binary search on integer roles.
    for i in range(2, 128):
        v = 2**i
        low, r = 0, v
        while r - low > 1:
            t = (r+low)//2
            if a*(v*v-t*t) <= v*t:
                r = t
            else:
                low = t
        b = v-r
        d = b*(b-1)+2*b*r
        x = v + Q(1, 16)
        eps = Q(1, 64*v)
        if b >= 2 and x*x < goal*d:
            break
    else:
        raise AssertionError((a, scale))
    assert b+r*(1+eps) < x
    assert a*d < r*(1-eps)*x
    # Test the replication inequalities. Existence of large prime orders
    # is separate. The trial values of p here need not be prime.
    for j in range(128):
        l = 2**j
        p = d*l+1
        price = (l*x*x+9)/p
        gain = Q(r*l, p)*(1-eps)*x
        if price < goal and gain > a:
            break
    else:
        raise AssertionError((a, b, r))
    # No feasible strict margins on the low side, even without losses.
    ideal = Q(v*v, d)
    information = Q(r*v, d)
    assert ideal**2-ideal-information**2 == Q(b*v*v, d*d)
    assert information > a and ideal > below
    assert price**2-price > gain**2
    return i, j


if __name__ == "__main__":
    results = [test(Q(j, 16), 2**i) for j in range(1, 129) for i in (4, 8, 12, 16, 24)]
    print(len(results), *(max(x) for x in zip(*results)))
