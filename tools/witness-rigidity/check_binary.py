"""Exhaustive and factored tests of the one-call reduction.

The large tests emulate the weighted oracle by summing over switch and
vertex bits and eliminating private variables in pairs. This costs
exponential time in m. No step of the decoder enumerates vertex subsets.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd

from binary import build, physical, recover, repetitions


def reference(m, edges):
    return sum(all(not (x >> i & 1 and x >> j & 1) for i, j in edges)
               for x in range(1 << m))


def whole_histogram(code):
    counts = Counter()
    for x in range(1 << code.r):
        y = code.encode(x)
        if not code.accepts(y) or y % (1 << code.r) != x:
            raise AssertionError("systematic")
        counts[y.bit_count()] += 1
    return counts


def eliminate(code, m):
    """Eliminate pairs from the actual masks without reference to edges."""
    free = (1 << (m+1))-1
    unary = [row for row in code.masks if row <= free]
    tests = []
    rest = {row: [] for row in code.masks if row > free and row.bit_count() == 1}
    for row in code.masks:
        if row > free:
            rest[row & ~free].append(row & free)
    for pair in rest.values():
        u, v = pair
        tests.append(u ^ v)
    entries = Counter()
    for z in range(1 << (m+1)):
        ones = sum((z & row).bit_count() % 2 for row in unary)
        diffs = sum((z & row).bit_count() % 2 for row in tests)
        entries[(ones, len(unary)-ones, diffs, len(tests)-diffs)] += 1
    return entries


def inspect(m, edges, weights, direct):
    code = build(m, edges)
    e = len(edges)
    if (code.n != physical(m, e) or code.r != m+1+repetitions(m)*(2+3*e)
            or code.masks[:code.r] != tuple(1 << i for i in range(code.r))
            or len(set(code.masks)) != code.n or not code.accepts(0)
            or any(not 1 <= row.bit_count() <= 3 for row in code.masks)):
        raise AssertionError("layout")
    counts = whole_histogram(code) if direct else None
    entries = eliminate(code, m)
    truth = reference(m, edges)
    for a, b in weights:
        raw = sum(v*b**i*a**j*(2*a*b)**k*(a*a+b*b)**l
                  for (i, j, k, l), v in entries.items())
        if direct:
            full = sum(v*b**i*a**(code.n-i) for i, v in counts.items())
            if full != raw:
                raise AssertionError(("elimination", m, e, a, b))
        if a == b:
            if raw != (1 << code.r)*a**code.n:
                raise AssertionError("fair")
            continue
        p = Fraction(raw, (a+b)**code.n)
        found = recover(m, e, a, b, p)
        if found != truth:
            raise AssertionError((m, edges, a, b, found, truth))
    return (1 << code.r) if direct else 0


def main():
    weights = [(a, b) for a in range(1, 6) for b in range(1, 6) if gcd(a, b) == 1]
    direct = words = graphs = 0
    for m in range(6):
        possible = list(combinations(range(m), 2))
        for mask in range(1 << len(possible)):
            edges = [edge for i, edge in enumerate(possible) if mask >> i & 1]
            small = m+1+repetitions(m)*(2+3*len(edges)) <= 15
            words += inspect(m, edges, weights, small)
            direct += small
            graphs += 1
    # A fair-odds control. Same dimensions, different independent-set counts.
    path = [(0, 1), (1, 2), (2, 3)]
    star = [(0, 1), (0, 2), (0, 3)]
    if not (reference(4, path) == 8 and reference(4, star) == 9):
        raise AssertionError("fair control")
    print("graphs", graphs, "distinct_biases", len(weights)-1, "decodings", graphs*(len(weights)-1))
    print("fully_enumerated", direct, "codewords", words, "fair_controls", graphs)
    m = 10
    edges = list(combinations(range(m), 2))
    code = build(m, edges)
    inspect(m, edges, [(2, 1), (1, 2), (3, 5), (97, 101)], False)
    print("complete_graph", m, "message", code.r, "physical", code.n,
          "degree", code.degree, "answer", m+1)


if __name__ == "__main__":
    main()
