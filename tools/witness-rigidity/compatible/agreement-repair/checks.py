"""Exact finite checks of support obstructions and repair constants."""

from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
from runpy import run_path


def partitions(n):
    if n == 0:
        yield ()
        return
    for p in partitions(n-1):
        for label in range(max(p, default=-1)+2):
            yield p + (label,)


def blocked(a, b, d):
    # Source edges point from the first label to the second. Target edges
    # reverse this direction. A nonzero circulation exists iff there is a cycle.
    graph = {}
    for i, t in enumerate(d):
        if not t:
            continue
        x, y = (0, a[i]), (1, b[i])
        if t < 0:
            x, y = y, x
        graph.setdefault(x, set()).add(y)
    while graph:
        sinks = [x for x in graph if graph[x].isdisjoint(graph)]
        if not sinks:
            return False
        for x in sinks:
            graph.pop(x)
    return True


def discrepancy(a, d):
    counts = Counter()
    for x, v in zip(a, d):
        counts[x] += v
    return (+counts).total()


def two(n, cap):
    # Work in counts after common states have been cancelled. Zero total
    # means both lists have the same size, the sum of the positive counts.
    data = [(d, sum(max(x, 0) for x in d)) for d in product(range(-cap, cap+1), repeat=n)
            if sum(d) == 0 and 0 < sum(max(x, 0) for x in d) <= cap]
    hist = Counter()
    for a, b in product(partitions(n), repeat=2):
        peak = unif = Fraction(0)
        seen = {}
        for d, length in data:
            sign = tuple((x > 0) - (x < 0) for x in d)
            if sign not in seen:
                seen[sign] = blocked(a, b, sign)
            if seen[sign]:
                units = discrepancy(a, d) + discrepancy(b, d)
                assert units > 0
                ratio = Fraction(length, units)
                peak = max(peak, ratio)
                if d == sign:
                    unif = max(unif, ratio)
        assert peak == unif <= n//2
        hist[str(peak)] += 1
    assert str(n//2) in hist
    print(n, "states,", len(data), "signed differences per pair of readings,", dict(hist))


def three():
    ref = run_path(str(Path(__file__).resolve().parents[1] / "layer-transport" / "checks.py"))
    for n in range(1, 21):
        table = ref["labels"](n)
        active = [z for z in table if z[0] > 0]
        rows = [[int(table[z][i] == lab) for z in active] for i in range(3)
                for lab in set(table[z][i] for z in active)]
        # A full column rank proves that even a signed cancellation is impossible.
        assert ref["rank"](rows) == len(active)
        diff = [(-1)**b * 2**(l-1) for l, b, _ in active]
        gaps = [sum(x*y for x, y in zip(diff, row)) for row in rows]
        assert sorted(x for x in gaps if x) == [-1, 1]
        assert sum(abs(x) for x in diff) == 6*(2**n-1)
    print("20 geometric truncations with full column rank and one unmatched unit")


if __name__ == "__main__":
    two(4, 6)
    two(5, 3)
    three()
