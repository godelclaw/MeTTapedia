"""Audit the complete three-dimensional fibre histogram from three.cpp --profiles."""

from collections import Counter
from fractions import Fraction
from heapq import heapify, heapreplace
from math import prod
import sys


def worst(sizes):
    """Minimum local return under the integral multiplicity sum constraint."""
    heap = [-Fraction(1, n) for n in sizes for _ in range(n)]
    heapify(heap)
    answers = []
    remaining = None
    while True:
        if remaining is None and heap[0] >= 3 * max(heap):
            remaining = 3
        answers.append(-sum(heap) * Fraction(3, 2)**len(answers))
        if remaining is not None:
            remaining -= 1
            if remaining == 0:
                return min(answers), answers.index(min(answers))
        for _ in range(9):
            heapreplace(heap, heap[0] / 3)


def check(lines):
    counts, accounted = {}, Counter()
    minima = {}
    seen = set()
    lost = split = 0
    failed_entropy = 0
    for line in lines:
        tag, *data = line.split()
        if tag == 'split':
            split = int(data[0])
        elif tag == 'sizes':
            m, *p = map(int, data)
            key = tuple(p)
            assert m > 0 and key not in seen and 0 < min(p) and p == sorted(p)
            seen.add(key)
            assert sum(p) == 27 and 8 <= len(p) < 16
            accounted[len(p)] += m
            if prod(n**n for n in p) * 8**27 > 27**27:
                failed_entropy += m
            lower, degree = worst(p)
            minima[len(p)] = min(minima.get(len(p), 27), lower)
            if lower < 8:
                assert p == [1, 2, 2, 2, 4, 4, 4, 8]
                assert lower == Fraction(89, 12)
                print("order obstruction", m, lower, "degree", degree)
                lost += m
        else:
            assert int(tag) not in counts
            counts[int(tag)] = int(data[0])
    assert sum(counts.values()) == 3**18 and min(counts) == 8
    assert min(counts.values()) > 0 and max(counts) <= 27
    assert lost == split == 1872
    assert accounted == {k: v for k, v in counts.items() if k < 16}
    # Convexity of u log u bounds the product by taking all but one
    # nonempty fibre to be singletons. At 16 outputs this leaves 12.
    assert 12**12 * 8**27 <= 27**27
    print("profiles", len(seen), "maps", sum(accounted.values()))
    print("below entropy threshold", failed_entropy)
    for k in sorted(minima):
        print(k, accounted[k], minima[k])


if __name__ == "__main__":
    check(sys.stdin)
