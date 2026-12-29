"""Sort by exhaustive permutations and check the incidence estimate by integers."""

from fractions import Fraction as F
from itertools import permutations, product
from math import comb


def dual():
    # The event can be placed first by relabeling points.
    cases = 0
    for f in product((-1, 0, 1, 3), repeat=5):
        for size in range(6):
            primal = max(sum(order[:size]) for order in permutations(f))
            dual = min(size*t + sum(max(0, y-t) for y in f) for t in f)
            assert primal == dual
            cases += 1
    return cases


def count(m, a, n):
    # Number of strings of each score, as opposed to a probability calculation.
    counts = [comb(m, k) * a**k * (n-a)**(m-k) for k in range(m+1)]
    assert sum(counts) == n**m
    room = counts[0]
    gain = 0
    for k in reversed(range(m+1)):
        used = min(counts[k], room)
        gain += k * used
        room -= used
    assert room == 0
    mean = F(m*a, n)
    formula = min(mean, mean-1 + 2*F(counts[0], n**m))
    return F(gain, n**m), formula


def main():
    # When scores of two or more outnumber zeros, the shortcut can overstate gain.
    assert count(3, 1, 2) == (F(3, 8), F(3, 4))
    lower = F(77637, 100000)
    slope = F(13055, 1000000)
    off = F(1817, 1838)
    slacks = []
    for m in range(101):
        best, formula = count(m, 21, 1838)
        assert best == formula
        slacks.append(best*off**(100-m) - lower + slope*(100-m))
    assert min(slacks) > 0
    assert lower/2 - slope*F(1003, 1000) > F(37508, 100000)
    print(dual(), "tail identities,", len(slacks), "group sizes,",
          "least slack at", slacks.index(min(slacks)))


if __name__ == "__main__":
    main()
