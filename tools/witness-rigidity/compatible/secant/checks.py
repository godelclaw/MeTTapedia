"""Check the collision bound against every fibre profile up to three trits."""

from collections import Counter
from fractions import Fraction
from heapq import heapify, heapreplace


def partitions(size, start=1):
    if size == 0:
        yield ()
    for first in range(start, size + 1):
        for rest in partitions(size - first, first):
            yield (first, *rest)


def price(profile):
    """Exact minimum allowing arbitrary orders with the multiplicity sum bound."""
    n = sum(profile)
    heap = [-Fraction(1, k) for k in profile for _ in range(k)]
    heapify(heap)
    answers = []
    balanced = None
    while True:
        if balanced is None and heap[0] >= 3 * max(heap):
            balanced = len(answers)
        answers.append(-sum(heap) * Fraction(3, 2)**len(answers))
        if balanced is not None and len(answers) >= balanced + 3:
            return min(answers)
        for _ in range(n // 3):
            heapreplace(heap, heap[0] / 3)


def check(n):
    count = Counter()
    control = None
    for p in partitions(n):
        energy = sum(x*x for x in p)
        h = energy // n
        value = Fraction((2*h + 1)*n - energy, h*(h + 1))
        cauchy = Fraction(n*n, energy)
        worst = price(p)
        assert cauchy <= value <= worst <= len(p)
        assert (value == len(p)) == (max(p) - min(p) <= 1)
        count["profiles"] += 1
        count["improved"] += value > cauchy
        count["exact"] += value == len(p)
        count["loss"] += worst < len(p)
        if worst < len(p) and control is None:
            control = (p, value, worst)
    print(n, dict(count), "first relaxed loss", control)
    return count["profiles"]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions for this verifier")
    assert [check(n) for n in (3, 9, 27)] == [3, 30, 3010]
