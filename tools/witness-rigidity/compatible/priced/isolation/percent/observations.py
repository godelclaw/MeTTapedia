"""Stable partitions, signed tests, conditional tilts and two exchange failures."""
from fractions import Fraction
from itertools import product
from math import prod

from crossings import subsets


def partitions(points, masks, cells, chosen):
    """Select whole cylinders one at a time, in order of least uncovered word."""
    if not points:
        yield dict(chosen)
        return
    x = min(points)
    for s in masks:
        cell = cells[x, s]
        if cell <= points:
            yield from partitions(points - cell, masks, cells, chosen + [(y, s) for y in cell])


def check():
    n = 3
    xs = tuple(product((0, 1), repeat=n))
    masks = subsets(range(n))
    cells = {(x, s): {y for y in xs if all(x[i] == y[i] for i in s)}
             for x in xs for s in masks}
    stable = list(partitions(set(xs), masks, cells, []))
    graphs = subsets([(0, 2), (1, 2)])
    count = tilted = 0
    for g in graphs:
        legal = [x for x in xs if all(not (x[i] and x[j]) for i, j in g)]
        w = {x: 179 ** (n - sum(x)) for x in legal}
        for left in ({0, 1}, {2}):
            def score(i, x):
                if i not in left or any(x[j] for j in range(n) if (i, j) in g or (j, i) in g):
                    return 0
                return 179 if x[i] else -1

            for h in (Fraction(1, 400), Fraction(-1, 400), Fraction(-1, 2)):
                table = {(x, s): prod(1 + h * score(i, x) for i in s)
                         for s in masks for x in legal}
                for u in stable:
                    count += 1
                    assert sum(w[x] * table[x, u[x]] for x in legal) == sum(w.values())
                    tilted += any(table[x, u[x]] < 0 for x in legal)

    # Under a fair law, use twice the indicator of an active bit at each site.
    tests = {(x, s): prod(2*x[i] for i in s) for s in masks for x in xs}
    bad = bias = pairs = 0
    for u, v in product(stable, repeat=2):
        pairs += 1
        shared = {x: u[x] & v[x] for x in xs}
        for x in xs:
            for i in range(n):
                y = x[:i] + (1 - x[i],) + x[i+1:]
                assert (i in shared[x]) == (i in shared[y])
        assert sum(2 * x[i] - 1 for x in xs for i in shared[x]) == 0
        bad += any(shared[x] != shared[y] for x in xs for y in cells[x, shared[x]])
        bias += sum(tests[x, shared[x]] for x in xs) != len(xs)
    print(len(stable), count, tilted, pairs, bad, bias)
    assert 0 < bias < bad < pairs
    assert tilted > 0


if __name__ == "__main__":
    check()
