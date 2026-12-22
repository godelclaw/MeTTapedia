"""Exact local weight tests for ternary quadratic observations."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product

FIELD = range(3)
PLANE = list(product(FIELD, repeat=2))


@lru_cache(maxsize=None)
def guarantee(profile):
    """Minimum over all degrees s and nonnegative integral orders of sum <= 3s.

    A unit of order removes two thirds of the current weight at one point.
    Each point gives a decreasing sequence of marginal losses. Taking the
    largest available loss is optimal for every prefix. Once weights have
    ratio at most three, the next nine units divide every weight by three
    (up to ties). At s+3 the normalized sum grows by 9/8. Check all residues.
    """
    w = [Q(1, size) for size in profile for _ in range(size)]
    assert len(w) == 9
    stop = None
    best = sum(w)
    s = 0
    while True:
        best = min(best, sum(w) * Q(3, 2)**s)
        if stop is None and max(w) <= 3 * min(w):
            stop = s + 2
        if s == stop:
            return best
        for _ in range(3):
            w[w.index(max(w))] /= 3
        s += 1


def price(a, c):
    return sum(1 if (a + j*c) % 3 else Q(1, 3) for j in FIELD)


def profile(labels):
    return tuple(sorted(Counter(labels).values()))


def check():
    # Two tests on a merged pair. The two maxima require different inputs.
    left, right = [Q(1, 3), 1], [1, Q(1, 3)]
    assert max(left) + max(right) == 2
    assert max(a + b for a, b in zip(left, right)) == Q(4, 3)

    count = Counter()
    minima = {}
    for coeff in product(FIELD, repeat=10):
        i, j, k, l, m, n, a, b, c, d = coeff
        independent = any(v % 3 for v in (i*m-j*l, i*n-k*l, j*n-k*m))
        rank = 2 if independent else int(any(coeff[:6]))
        p = profile(((i*s*s + j*s*t + k*t*t + a*s + b*t) % 3,
                     (l*s*s + m*s*t + n*t*t + c*s + d*t) % 3)
                    for s, t in PLANE)
        value = guarantee(p)
        count[rank] += 1
        minima[rank] = min(minima.get(rank, value), value)
        if rank == 2:
            assert value >= 4
        if rank == 1:
            assert value >= 2
        if i == j == l == m == n == 0 and k:
            assert value >= price(a, c) * price(d, c)
            if (a, b, c, d, k) == (1, 0, 1, 1, 1):
                assert len(p) == 6 < price(a, 0) * price(d, 0)
                assert price(a, c) * price(d, c) == Q(49, 9)
        if a == d == 1 and b == c == 0:
            assert value >= 4
    for rank in sorted(count):
        print(rank, count[rank], minima[rank])
    assert sum(count.values()) == 3**10


if __name__ == "__main__":
    check()
