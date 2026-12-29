"""Compare inclusion-exclusion and the moment bounds with exact rationals."""
from fractions import Fraction
from itertools import combinations
from math import comb, log
from balance import cover


def partitions(m, q, lo=0):
    if q == 1:
        yield (m,)
    else:
        for i in range(lo, 1 + m // q):
            for rest in partitions(m - i, q - 1, i):
                yield (i,) + rest


def check(sizes):
    m = sum(sizes)
    q = len(sizes)
    coeff = cover(sizes)
    terms = [0] * (m + 1)
    for k in range(q + 1):
        for subset in combinations(sizes, k):
            terms[m - sum(subset)] += (-1) ** k
    for r, hits in enumerate(coeff):
        assert hits == sum(c * comb(n, r) for n, c in enumerate(terms) if c)
        total = comb(m, r)
        absent = sum(comb(m - a, r) for a in sizes)
        bad = total - hits
        assert bad <= absent
        assert (total + absent) * bad >= total * absent
        for a, b in combinations(sizes, 2):
            assert comb(m - a - b, r) * total <= comb(m - a, r) * comb(m - b, r)
    return len(coeff)


def scale(q, a):
    m = q * a
    # This floating-point test only locates a sample size for an exact comparison.
    r = int(min(m, q * log(q)) / 4)
    mean = Fraction(q * comb(m - a, r), comb(m, r))
    assert mean >= 1
    return mean


if __name__ == "__main__":
    profiles = [s for q in range(1, 8) for m in range(21) for s in partitions(m, q)]
    print(len(profiles), "class vectors,", sum(map(check, profiles)), "sample sizes")
    scales = [scale(q, a) for q in range(2, 257) for a in (1, 2, 3, 5, 13, 64, 256)]
    print(len(scales), "balanced lower controls, minimum mean", min(scales))
