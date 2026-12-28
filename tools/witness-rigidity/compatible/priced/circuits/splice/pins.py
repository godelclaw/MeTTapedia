"""Exact controls for every four-vertex graph, pinning and exterior test."""

from itertools import product, combinations
from fractions import Fraction as Q
from collections import defaultdict


def run():
    vertices = range(4)
    pairs = list(combinations(vertices, 2))
    words = list(product((0, 1), repeat=4))
    total = single = double = 0
    for use in product((False, True), repeat=len(pairs)):
        edges = [e for e, a in zip(pairs, use) if a]
        adj = [{v for e in edges if u in e for v in e if v != u} for u in vertices]
        valid = {
            x: 299 ** (4 - sum(x))
            for x in words
            if not any(x[u] and x[v] for u, v in edges)
        }
        for pin in product((0, 1, None), repeat=4):
            w = {
                x: a
                for x, a in valid.items()
                if all(z is None or x[i] == z for i, z in enumerate(pin))
            }
            if not w:
                continue
            total += 1
            if all(z is None for z in pin):
                assert 300 * sum(a * sum(x) for x, a in w.items()) <= 4 * sum(
                    w.values()
                )
                for i, j in edges:
                    nb = adj[i] | adj[j]
                    dark = sum(a for x, a in w.items() if not any(x[k] for k in nb))
                    assert Q(dark, sum(w.values())) >= Q(299, 300) ** len(nb)
            for i in vertices:
                if pin[i] is not None:
                    continue
                free = all(pin[k] == 0 for k in adj[i])
                groups = defaultdict(lambda: [0, 0])
                for x, a in w.items():
                    groups[x[:i] + x[i + 1 :]][x[i]] += a
                for zero, one in groups.values():
                    assert zero >= 299 * one
                    if free:
                        assert zero == 299 * one
                        single += 1
            for i, j in edges:
                if pin[i] is not None or pin[j] is not None:
                    continue
                if any(pin[k] != 0 for k in (adj[i] | adj[j]) - {i, j}):
                    continue
                groups = defaultdict(lambda: [0, 0, 0, 0])
                for x, a in w.items():
                    groups[tuple(x[k] for k in vertices if k not in (i, j))][
                        2 * x[i] + x[j]
                    ] += a
                for a, b, c, d in groups.values():
                    assert a == 299 * b == 299 * c and d == 0
                    double += 1
    print("positive pins, free-bit fibers, free-edge fibers", total, single, double)
    # Without stability two distinct observations can have overlapping cylinders.
    paths = list(product((0, 1), repeat=2))

    def probe(x):
        return int(x[0] != x[1])

    def cell(x):
        return {y for y in paths if y[probe(x)] == x[probe(x)]}

    assert any(probe(y) != probe(x) for x in paths for y in cell(x))
    assert set.intersection(cell((0, 0)), cell((0, 1))) == {(0, 1)}


if __name__ == "__main__":
    run()
