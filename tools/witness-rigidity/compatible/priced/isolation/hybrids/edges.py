"""Exact weighted enumeration of samples, conditioned pairs and recombinations."""

from fractions import Fraction
from itertools import product
from math import prod


def samples(edges):
    for left in product(range(2), repeat=2):
        right = tuple(int(not any(left[i] for i, t in edges if t == j))
                      for j in range(2, 5))
        word = left + right
        assert all(not word[i] or not word[j] for i, j in edges)
        yield word, 100 ** (2 - sum(left))


def pair_count(rows, pairs):
    return sum(a * b * sum(x[i] * z[j] for i, j in pairs)
               for x, a in rows for z, b in rows)


def combined_count(rows, owner, pairs):
    size = 1 + max(owner)
    result = 0
    for draws in product(rows, repeat=size):
        z = tuple(draws[j][0][i] for i, j in enumerate(owner))
        result += prod(w for _, w in draws) * sum(z[i] * z[j] for i, j in pairs)
    return result


def main():
    edges = list(product(range(2), range(2, 5)))
    cases = positive = controls = 0
    for mask in range(1 << len(edges)):
        graph = [e for k, e in enumerate(edges) if mask >> k & 1]
        rows = list(samples(graph))
        degree = [sum(i in e for e in graph) for i in range(5)]
        d = max(degree)
        assert sum(w for _, w in rows) == 101**2
        for i, j in graph:
            p = Fraction(pair_count(rows, [(i, j)]), 101**4)
            assert p == Fraction(100, 101)**degree[j] / 101
        for i in range(2):
            assert sum(degree[j] for a, j in graph if a == i) <= d*d
        for select in range(1, 16):
            sub = [r for k, r in enumerate(rows) if select >> k & 1]
            mass = sum(a for _, a in sub)
            for owners in ((0, 0, 1, 1, 1), (0, 1, 0, 1, 1),
                           (0, 1, 2, 0, 1), (0, 0, 0, 0, 0)):
                cross = [(i, j) for i, j in graph if owners[i] != owners[j]]
                numerator = combined_count(sub, owners, graph)
                lhs = Fraction(numerator, mass**(1 + max(owners)))
                rhs = Fraction(pair_count(sub, cross), mass**2)
                assert lhs == rhs
                cases += 1
                positive += lhs > 0
                controls += lhs != Fraction(pair_count(sub, graph), mass**2)
    assert controls > 0 and positive > 0
    assert Fraction(100, 101)**100 / 101 >= Fraction(366, 100000)
    assert Fraction(366, 100000) * Fraction(4898, 100) >= Fraction(179, 1000)
    difference = Fraction(179, 51000) - Fraction(175, 50000)
    assert 20000 / difference == 2040000000
    print(cases, "conditional identities,", positive, "positive,",
          controls, "fail if internal edges are included")


if __name__ == "__main__":
    main()
