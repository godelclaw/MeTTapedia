"""Bounded filters tested against a finite language containing dense solution sets."""
from fractions import Fraction
from itertools import combinations
from math import comb
from random import Random

from rounds import buckets


def isolated(columns, s):
    return any((col & s).bit_count() == 1 for col in columns)


def example():
    # 64 points, six rounds of pairs. Arbitrary described sets can be
    # large. In particular every full pair misses the full universe.
    m, B, a, d = 2, 32, 2, 4
    M = m*B
    assert (16*M)**2 * (2*a)**d <= B**(d+2)
    language = [0b111, 0b1111, (1 << 8)-1, (1 << M)-1]
    assert len(language) == 1 << a
    rng = Random(53)
    parts = sum((buckets(rng.sample(range(M), M), m, M) for _ in range(d+2)), [])
    assert len(parts) == B*(d+2)
    for size in range(1, a+1):
        for s in combinations(range(M), size):
            assert isolated(parts, sum(1 << i for i in s))
    assert all(isolated(parts, s) for s in language if 8*s.bit_count() <= B)
    assert not isolated(parts, language[-1])
    extras = [1 << rng.randrange(M) for _ in range(8*m*(a+1))]
    assert all(isolated(parts+extras, s) for s in language)
    # The number of valid choices is counted by subsets missed in these
    # nested dense sets. Hitting the smaller one suffices here.
    hit = M**len(extras)-(M-8)**len(extras)
    assert 2*hit > M**len(extras)
    print(sum(comb(M, i) for i in range(1, a+1)), "small subsets,",
          len(language), "descriptions,", len(parts+extras), "filters")


def intermediate():
    # Use exact occupancy probabilities for two rounds. No assumptions
    # about the language except the bound on its number of descriptions.
    cases = 0
    for B in (32, 64, 128, 256):
        for m in (1, 2, 3, 10):
            for a in range(B//8):
                size = B*m
                for s in range(a+1, B//8+1):
                    j = s//2
                    p = comb(B, j)*Fraction(comb(j*m, s), comb(size, s))
                    assert 2**a * p**2 <= Fraction(1, 2**(a+1))
                    cases += 1
                dense = B//8+1
                assert 2*(size-dense)**(8*m) <= size**(8*m)
    print(cases, "exact containment tests")


def powers():
    for k in range(6, 21):
        q = 2**k
        for exponent, rounds, divisor in [(4, 4, 32), (5, 3, 512)]:
            B, a = q**(exponent-1), q**2//divisor
            assert (16*q**exponent)**2 * (2*a)**(rounds-2) == B**rounds
            assert 8*q*(a+1) <= B
    print(2*(k-5), "power parameters")


if __name__ == "__main__":
    example()
    intermediate()
    powers()
