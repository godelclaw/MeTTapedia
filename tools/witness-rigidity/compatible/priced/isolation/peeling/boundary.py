"""Verify the interpolation inequality and its slice recurrence exactly."""
from fractions import Fraction
from itertools import product
from math import comb


def curve(n):
    values = [Fraction(0)]
    previous = 0
    for j in range(n+1):
        layer = comb(n, j)
        base = values[-1]
        values.extend(base + Fraction(i*previous, layer) for i in range(1, layer+1))
        previous = layer
    assert len(values) == (1 << n)+1 and values[-1] == (1 << n)-1
    return values


def recurrence(n):
    h = curve(n)
    g = curve(n+1)
    trials = ties = 0
    for a in range((1 << n)+1):
        for b in range(a+1):
            if a+b == 2 << n:
                continue
            assert min(h[a], b)+min(h[b], a) <= g[a+b]
            ties += min(h[a], b)+min(h[b], a) == g[a+b]
            trials += 1
    print("smaller dimension, slice pairs, equal", n, trials, ties)


def families(n):
    h = curve(n)
    m = 1 << n
    mid = Fraction((n+1)*comb(n, n//2), 2*(n//2+1))
    seen = [m]*(m+1)
    equal = proper = 0
    for bits in product((False, True), repeat=m):
        size = sum(bits)
        rim = sum(bits[x] and any(not bits[x ^ (1 << i)] for i in range(n))
                  for x in range(m))
        assert mid*min(size, m-size) <= Fraction(m*rim, 2)
        if size < m:
            assert size-rim <= h[size]
            equal += size-rim == h[size]
            proper += 1
        seen[size] = min(seen[size], rim)
    total = 0
    for j in range(n):
        total += comb(n, j)
        assert seen[total] == total-h[total] == comb(n, j)
    print("sites, proper families, equal, exact minima, interpolated bounds",
          n, proper, equal, seen[:-1], [str(i-h[i]) for i in range(m)])


if __name__ == "__main__":
    for n in range(5):
        families(n)
    for n in range(11):
        recurrence(n)
