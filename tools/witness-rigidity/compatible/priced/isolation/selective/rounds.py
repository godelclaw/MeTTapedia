"""Direct sampling, exact finite controls and the quartic parameter range."""
from fractions import Fraction
from itertools import permutations
from math import comb, factorial
from random import Random


def buckets(order, m, size):
    return [sum(1 << x for x in order[i:i+m] if x < size)
            for i in range(0, len(order), m)]


def first_failure(columns, size):
    def missed(s):
        return all((f & s).bit_count() != 1 for f in columns)
    return min((s.bit_count() for s in range(1, 1 << size) if missed(s)), default=size+1)


def partitions():
    B, m, size = 4, 2, 7
    seen = [0]*(B+1)
    enclosed = [0]*(B+1)
    for p in permutations(range(B*m)):
        row = buckets(p, m, size)
        assert sum(row) == (1 << size)-1
        for s in range(1, B+1):
            t = (1 << s)-1
            if all((t & f).bit_count() != 1 for f in row):
                seen[s] += 1
            if t & sum(row[:s//2]) == t:
                enclosed[s] += 1
    for s in range(1, B+1):
        j = s//2
        exact = Fraction(comb(j*m, s), comb(B*m, s))
        assert Fraction(enclosed[s], factorial(B*m)) == exact <= Fraction(j, B)**s
        assert seen[s] <= comb(B, j)*enclosed[s]
        assert seen[s]**2 * B**s <= factorial(B*m)**2 * (2*s)**s
    print(factorial(B*m), "rounds, missed and enclosed counts", seen[1:], enclosed[1:])


def repeated():
    # Two perfect matchings form a single cycle. Repeating the same matching
    # instead breaks selectivity as soon as both endpoints are offered.
    first = buckets(list(range(16)), 2, 16)
    second = buckets(list(range(1, 16))+[0], 2, 16)
    assert first_failure(first+second, 16) == 16
    assert first_failure(first*2, 16) == 2
    assert (16*16)**2 * 4**10 == 8**12
    rng = Random(621)
    rows = [buckets(rng.sample(range(16), 16), 2, 16) for _ in range(12)]
    columns = sum(rows, [])
    assert len(columns) == 96
    assert all(sum((f >> y) & 1 for f in columns) == 12 for y in range(16))
    assert first_failure(columns, 16) > 2
    print(3*((1 << 16)-1), "nonempty sets checked across three lists")


def quartic():
    # Direct union bound with the exact containment probabilities.
    count = 0
    for q in (8, 16, 32, 64):
        size, B, a = q**4, q**3, q**2//32
        assert (16*size)**2 * (2*a)**2 == B**4
        for s in range(1, a+1):
            j = s//2
            cover = comb(B, j)*Fraction(comb(j*q, s), comb(size, s))
            assert comb(size, s)*cover**4 <= Fraction(1, 2**s)
            count += 1
    print(count, "quartic size tests up to", q**4, "points")


if __name__ == "__main__":
    partitions()
    repeated()
    quartic()
