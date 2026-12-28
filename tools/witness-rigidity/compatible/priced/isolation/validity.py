"""Exact frequency controls for all nonempty subsets of a small cube."""

from collections import Counter
from fractions import Fraction


def sections(n):
    whole = (1 << (1 << n)) - 1
    forms = []
    for row in range(2 << n):
        forms.append(sum(1 << x for x in range(1 << n)
                         if (row & 1) == ((row >> 1 & x).bit_count() & 1)))
    counts = Counter({whole: 1})
    yield counts
    for _ in range(n + 1):
        next_counts = Counter()
        for u, count in counts.items():
            for v in forms:
                next_counts[u & v] += count
        counts = next_counts
        yield counts


def check(n):
    tables = list(sections(n))
    tested = 0
    worst = Fraction(1)
    for k, table in enumerate(tables):
        assert table.total() == 2 ** (k * (n + 1))
    for s in range(1, 1 << (1 << n)):
        size = s.bit_count()
        k = (2 * size - 1).bit_length()
        assert 2 * size <= 1 << k <= 4 * size
        ways = sum(count for f, count in tables[k].items() if (s & f).bit_count() == 1)
        p = Fraction(ways, tables[k].total())
        worst = min(worst, p)
        assert p >= Fraction(1, 8)
        tested += 1
    return tested, worst


def main():
    for n in range(5):
        print(n, *check(n))
    assert 2 * 7**8 < 8**8
    for d in range(20):
        for t in (13 + 8*d, 25 + 8*d, 500):
            v = (1 << t) // 100
            v -= v % 2
            assert (100*v - 1).bit_length() == t
            for n in ((8*d+3)*t, t*t):
                k = (n-1).bit_length()
                r = 1 + 100 * (2 + 3*t*4**k)
                b = (1+3*n + (1+v*(r+1)) + (1+v*(r+4)) + 2) * (k+2)
                assert b <= 6000 * v * t**6 <= 1 << (8*t)
                assert b**d * (1 << t) * ((1 << t) - 1) < 1 << n
                if n >= 64:
                    assert 8 * (n+2) * (b+1) <= b*b
    print("120 dimension checks")


if __name__ == "__main__":
    main()
