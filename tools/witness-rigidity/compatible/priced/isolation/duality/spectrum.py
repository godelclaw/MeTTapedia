"""Independently test every product up to each requested correction."""

from math import gcd, lcm, prod


def family(k, multiple):
    s = 2*multiple*lcm(*range(1, k+1))
    t = s*s
    m = prod(2*t//l-1 for l in range(1, k))
    b = s*(2*t-k)
    assert gcd(t*b, m) == 1
    r = pow(t*b, -1, m)
    for i in [1, 2, 5]:
        yield t, b*(r+i*m)


def direct(t, h, k):
    for d in range(1, k+1):
        for l in range(1, d+1):
            if d % l == 0:
                z = d//l
                assert l < t and z < h
                if gcd((t-l)*h+z, t*h-z) == 1:
                    return d, l, z
    raise AssertionError((t, h, k))


def check():
    count = 0
    for k in range(1, 41):
        for a in range(1, 5):
            for t, h in family(k, a):
                assert direct(t, h, k) == (k, k, 1)
                count += 1
    print("verified families", count, "max requested correction", k)


if __name__ == "__main__":
    check()
