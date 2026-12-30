"""Exact controls for short survival tests on the grid example."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product


def grids():
    examples = 0
    for k in range(2, 6):
        for d in range(2, 7):
            degree = Counter()
            together = set()
            for word in product(range(d), repeat=k):
                edge = [(i, word[:i]+word[i+1:]) for i in range(k)]
                degree.update(edge)
                for pair in combinations(edge, 2):
                    assert pair not in together
                    together.add(pair)
            assert len(degree) == k*d**(k-1)
            assert set(degree.values()) == {d}
            examples += 1
    print(examples, "grids checked")


def laws(k, d):
    # Only the center and its neighbors affect this observable.
    r = k-1
    n = d*r+1
    bits = [(2**r-1) << (j*r+1) for j in range(d)]
    allowed = [x for x in range(1 << n) if len({(x & b).bit_count() % 2 for b in bits}) == 1]
    assert len(allowed) == 2**(n+1-d)
    hist = defaultdict(int)
    for x in allowed:
        y = x
        while y:
            if y.bit_count() <= 2*r:
                hist[y] += 1
            y = (y-1) & x
    for y in range(1, 1 << n):
        if y.bit_count() < 2*r:
            assert hist[y]*2**y.bit_count() == len(allowed)
    # The union of two links reveals the parity equality.
    assert hist[bits[0] | bits[1]]*2**(2*r) == 2*len(allowed)

    def center(xs, p):
        counts = Counter(sum(not b & ~x for b in bits) for x in xs if x & 1)
        return sum(m*(1-p)**t for t, m in counts.items()) / len(xs)

    for p in (Q(1, d), Q(1, 2), Q(1), Q(0)):
        a, b = center(range(1 << n), p), center(allowed, p)
        z = p/2**r
        assert a == Q(1, 2)*(1-z)**d
        assert b == (1+(1-2*z)**d)/4
        assert b >= Q(1, 4)
        assert (a < b) == bool(p)
    return sum(1 for y in range(1, 1 << n) if y.bit_count() < 2*r)


if __name__ == "__main__":
    grids()
    tests = sum(laws(k, d) for k in range(2, 7) for d in range(2, 12//(k-1)+1))
    print(tests, "short test probabilities")
