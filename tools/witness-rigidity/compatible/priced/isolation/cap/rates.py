"""Check both the integer inverse and its scaling on affine spaces."""
from itertools import product, combinations
from math import comb
from fractions import Fraction


def lines(p, d):
    points = list(product(range(p), repeat=d))
    rows = set()
    for v in points:
        if not any(v):
            continue
        j = next(i for i, x in enumerate(v) if x)
        if v[j] != 1:
            continue
        for a in points:
            if a[j]:
                continue
            row = frozenset(tuple((x + t*y) % p for x, y in zip(a, v))
                            for t in range(p))
            assert len(row) == p
            rows.add(row)
    covered = set()
    for row in rows:
        for x, y in combinations(sorted(row), 2):
            assert (x, y) not in covered
            covered.add((x, y))
    n = len(points)
    assert len(covered) == comb(n, 2)
    assert len(rows)*comb(p, 2) == comb(n, 2)
    return len(rows)


def scaling(p, d):
    # The number of lines follows by counting pairs. Every point lies
    # on more than one line, and each other point shares only one.
    n = p**d
    u = p + 1
    m, rem = divmod(n*(n - 1), p*(p - 1))
    assert rem == 0
    assert (n - 1)//(p - 1) > 1
    assert n*(n + 1) > m*p*(p - 1)
    t = n - (u + 2)*u
    h = 2*p*p*u
    assert 2*h <= t and h*m*p*(p - 1) <= (h + 1)*t*t
    r = (n + u - 1)//u
    assert (r - 1)*u < n <= r*u
    assert n < (r + 1)*u
    coef_sq = Fraction(p*(p - 1), u*u)
    ratio_sq = Fraction(r*r, m)
    assert coef_sq < ratio_sq <= coef_sq*Fraction((n + u - 1)**2, n*(n - 1))
    return ratio_sq/coef_sq - 1


if __name__ == "__main__":
    primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
    checks = [(2, 6), (3, 4), (5, 3), (7, 3), (11, 2), (13, 2)]
    print(sum(lines(p, d) for p, d in checks), "lines checked")
    for p in primes:
        errors = [scaling(p, d) for d in range(10, 61)]
        assert all(x > y for x, y in zip(errors, errors[1:]))
    print(len(primes)*51, "exact ratio checks")
    for q in range(2, 500):
        k = 2*q
        assert Fraction(k*(k - 1), (k + 1)**2) > Fraction((q - 1)**2, q*q)
    print(498, "lower coefficients")
