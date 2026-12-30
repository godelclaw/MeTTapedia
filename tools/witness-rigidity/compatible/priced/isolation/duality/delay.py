"""Independently realize and test two-cycle extremizers at small heights."""

from itertools import product
from math import gcd


def spread(total, length, h):
    # Distribute evenly instead of using the clipped potential in Lean.
    q, r = divmod(total, length)
    result = [q+1]*r + [q]*(length-r)
    assert sum(result) == total and all(abs(x) <= h for x in result)
    return result


def realize(l, x, y, h, u, w):
    for shared in range(-l*h, l*h+1):
        if abs(-u-shared) <= x*h and abs(w-shared) <= y*h:
            tail = spread(shared, l, h) if l else []
            return [tail + spread(-u-shared, x, h), tail + spread(w-shared, y, h)]
    return None


def first(c, p, bound):
    a, b = map(len, c)
    r, s = map(sum, c)
    t, z = map(sum, p)
    # Search all multiplicities (including zeros) through the proposed length.
    for m in range(1+bound//a):
        for k in range(1+(bound-m*a)//b):
            if r*m+s*k <= 0 < t*m+z*k:
                yield m*a+k*b, m, k


def check():
    count = tested = 0
    for l, x, y, h in product(range(5), range(2, 6), range(1, 6), range(1, 5)):
        if l+y < 2:
            continue
        a, b = l+x, l+y
        for u, w in product(range(1, a*h+1), range(1, b*h+1)):
            tested += 1
            c = realize(l, x, y, h, u, w)
            assert (c is not None) == (u+w <= (x+y)*h)
            if c is None or gcd(u, w) != 1:
                continue
            v, z = next((v, z) for v in range(u) for z in range(1, w+1)
                        if u*z-w*v == 1)
            p = realize(l, x, y, h, v, z)
            assert p is not None
            bound = a*w+b*u
            assert list(first(c, p, bound)) == [(bound, w, u)]
            count += 1
    print("path and price tuples, primitive feasible cases", tested, count)


def units():
    for n in range(3, 51):
        t, s = (n+1)//2, (n+2)//2
        l, x, y = t-1, t, s-t+1
        assert l+x+y-1 == n
        c = realize(l, x, y, 1, 1, s)
        p = realize(l, x, y, 1, 0, 1)
        target = (n+1)**2//2
        assert list(first(c, p, target)) == [(target, s, 1)]
    print("unit extremizers", list(range(3, 11)),
          [(n+1)**2//2 for n in range(3, 11)])


if __name__ == "__main__":
    check()
    units()
