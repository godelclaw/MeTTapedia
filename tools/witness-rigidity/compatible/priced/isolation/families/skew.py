"""Independent exact rank and bounded-deletion checks for disjointness."""
from fractions import Fraction
from itertools import combinations
from math import comb, prod


def bounded(n, k):
    return [s for s in range(1 << n) if s.bit_count() <= k]


def rank(matrix):
    basis = {}
    for row in matrix:
        v = list(map(Fraction, row))
        for i in sorted(basis):
            if v[i]:
                v = [x-v[i]*y for x, y in zip(v, basis[i])]
        pivot = next((i for i, x in enumerate(v) if x), None)
        if pivot is not None:
            basis[pivot] = [x/v[pivot] for x in v]
    return len(basis)


def score(a, n, s, t):
    # Evaluate by multiplying differences, without computing polynomial coefficients.
    u = [i+1 for i in range(n) if s >> i & 1]
    v = [i+1 for i in range(n) if t >> i & 1]
    z = prod(x-y for x in u for y in v)*prod(-y for y in v)**(a-len(u))
    assert bool(z) == (s & t == 0)
    return z


def check_priority():
    checked = 0
    n = 4
    for a, b in ((1, 1), (2, 1), (2, 2)):
        rows = bounded(n, a)
        cols = bounded(n, b)
        for mask in range(1 << len(rows)):
            choices = [x for i, x in enumerate(rows) if mask >> i & 1]
            for k in range(1, 4):
                first = [[a for a in choices if not a & c] for c in cols]
                core = {x for line in first for x in line[:k]}
                assert len(core) <= k*comb(a+b, a)
                for d in range(k):
                    for lost in combinations(choices, d):
                        for line in first:
                            best = next((x for x in line if x not in lost), None)
                            after = next((x for x in line if x in core and x not in lost), None)
                            assert after == best
                            checked += 1
    return checked


def main():
    ranks = 0
    for a in range(4):
        for b in range(4):
            n = a+b+2
            if n > 7:
                continue
            rows = bounded(n, a)
            cols = bounded(n, b)
            r = rank([[score(a, n, s, t) for t in cols] for s in rows])
            assert r == comb(a+b, a)
            ranks += 1
            if (a, b) == (2, 3):
                print("n=7, rank on all", len(rows), "by", len(cols), "entries:", r)
    skew = [(1, 0), (0, 1)]
    assert all(not x & y for x, y in skew) and skew[0][0] & skew[1][1]
    assert sum(Fraction(1, comb((x | y).bit_count(), x.bit_count())) for x, y in skew) == 2
    print(ranks, "exact ranks,", check_priority(), "priority comparisons")


if __name__ == "__main__":
    main()
