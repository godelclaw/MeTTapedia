"""Check the global accounting without calling the proof generator."""

from fractions import Fraction
from itertools import product


def check_margin(b, c):
    d = (4 + 2*c) * b*b * 100000 * 48 * (b+2)
    e = 8*d*d + 10000
    for n in (d, 2*d-1, 2*d, e-1, e, e+1, 3*e-1, e*e):
        k, g = n//d, n//e
        margin = 100000 * (48 * (b+2) * k)
        assert n <= 2*d*k and 8*d*g <= k and 10000*g <= n
        assert 1200000*g <= margin and 100000*(2*k*48) <= margin
        assert (2+c)*b*b*2*margin == d*k <= n
    return 8


def slack():
    # Normalize by n, cancel the occupied endpoints on both sides.
    r = Fraction(1, 10000)
    g = r
    pairs = 2400000*r + 1
    centers = (pairs + 280 + 552*g) / 46
    skipped = 2 * (centers + Fraction(11, 10))
    direct = (384000*r + 1)/2
    assert skipped <= 25
    billed = 200*r + direct + 4 + 25 + g
    assert billed < 50
    print("spare bound", skipped, "margin after rounding", 50-billed)
    # This combination of inequalities alone cannot certify the larger budget.
    assert 192000 * Fraction(1, 100) > 50


def completions():
    # All four-by-four bipartite incidence matrices with a fixed
    # perfect matching, tested on histories of up to four fixed bits.
    n = 4
    vertices = range(2*n)
    off = [(i, n+j) for i in range(n) for j in range(n) if i != j]
    cases = 0
    histories = []
    for row in product((-1, 0, 1), repeat=2*n):
        if row.count(-1) < n:
            continue
        free = {i for i in vertices if row[i] < 0}
        maximal = {i for i in vertices if row[i] != 0}
        histories.append((free, maximal))
    for mask in range(1 << len(off)):
        undirected = {(i, i+n) for i in range(n)}
        undirected.update(p for j, p in enumerate(off) if mask >> j & 1)
        arcs = tuple(undirected | {(b, a) for a, b in undirected})
        for free, maximal in histories[::41]:
            g = sum(a in maximal and b in maximal for a, b in arcs)
            inside = {(a, b) for a, b in arcs if a in free and b in free}
            first = {a for a, _ in inside}
            assert len(first) <= len(inside) <= g
            assert len(free - first) <= n
            assert 2*len(free) <= 2*n + 2*g
            cases += 1
    print("graph and history pairs", cases)


if __name__ == "__main__":
    print("margin checks", sum(check_margin(b, c) for b in (1, 2, 8, 131, 2**256)
                               for c in (0, 1, 40401, 2**100)))
    slack()
    completions()
