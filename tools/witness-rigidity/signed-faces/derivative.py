"""Exact checks for the proof using only the gap in widths.

The three required pairs are disjoint, so reflecting one input of any
pair independently normalizes its desired coefficient to +1.
"""

from collections import Counter
from itertools import combinations, product
from math import comb, prod

SITES = range(6)
EDGES = list(combinations(SITES, 2))
PAIRS = [(0, 1), (2, 3), (4, 5)]
CROSS = [e for e in EDGES if e not in PAIRS]
VERTICES = [(i,) for i in SITES]


def column(edge, signs):
    """Coefficients of a face, from the mixed terms down to the constant."""
    a = dict(zip(edge, signs))
    return [prod(a.get(i, 0) for i in e) for e in EDGES + VERTICES + [()]]


GOAL = [int(e in PAIRS) for e in EDGES + VERTICES + [()]]
FACES = {e: [column(e, s) for s in product((-1, 1), repeat=len(e))]
         for e in EDGES + VERTICES + [()]}


def spans(columns):
    basis = {}
    for col in [*columns, GOAL]:
        for j in range(len(GOAL)):
            if not col[j]:
                continue
            if j not in basis:
                basis[j] = col
                break
            v = basis[j]
            col = [v[j]*x-col[j]*y for x, y in zip(col, v)]
        else:
            if len(basis) == len(columns):
                return True
            # A dependent family can be reduced to a smaller one.
            return False
    return False


def sizes(groups, budget, top):
    if not groups:
        yield ()
        return
    e, *rest = groups
    least = 2 if e in CROSS else 1
    most = min(top if e in PAIRS else 4, len(FACES[e]), budget - len(rest))
    for k in range(least, most + 1):
        for suffix in sizes(rest, budget-k, top):
            yield (k,) + suffix


def check(limit, only_pairs):
    """Exhaust composition by edge. A lone cross term cannot cancel.

    At each variable the linear coefficient vanishes, so a single
    occurrence with a nonzero coefficient is impossible.
    """
    counts = Counter()
    for c in range((limit-3)//2+1):
        for e in combinations(CROSS, c):
            for u in range(1 if only_pairs else min(6, limit-3-2*c)+1):
                for v in combinations(VERTICES, u):
                    groups = PAIRS + list(e) + list(v)
                    for ns in sizes(groups, limit, 3 if only_pairs else 4):
                        if any(sum(n for g, n in zip(groups, ns) if i in g) < 2
                               for i in SITES):
                            continue
                        menus = [combinations(FACES[g], n) for g, n in zip(groups, ns)]
                        for parts in product(*menus):
                            counts[sum(ns)] += 1
                            assert not spans([col for part in parts for col in part])
    return sorted(counts.items())


def maximum(n):
    # For q negative signs the sum is n-2q and the product is (-1)^q.
    hist = Counter()
    for parity in (-1, 1):
        for q in range(n+1):
            shift = parity*(-1)**q - (n-2*q)
            hist[parity, shift] += comb(n, q)
    return max(hist.values()), sorted(k for k in hist if hist[k] == max(hist.values()))


def check_degrees():
    for y in range(16, 24):
        if y > 18:
            assert 2*(24-y) < 12
            continue
        assert 32-y > 12 and 64-y > 40
        for singles in range(36-y):
            for doubles in range(36-y):
                available = 3*(35-y)-2*singles-doubles
                if available >= 56-singles:
                    assert y == 16 and singles+doubles <= 1


def covers(left):
    if not left:
        yield []
        return
    a, b = min(left)
    for k in range(7):
        line = {a, b, k}
        edges = set(combinations(sorted(line), 2))
        if len(edges) == 3 and edges <= left:
            for tail in covers(left-edges):
                yield [line, *tail]


def check_lines():
    count = 0
    for lines in covers(set(combinations(range(7), 2))):
        assert len(lines) == 7
        assert all(len(a & b) == 1 for a, b in combinations(lines, 2))
        count += 1
    assert count == 30


if __name__ == "__main__":
    assert [maximum(i)[0] for i in range(3, 7)] == [6, 10, 20, 35]
    assert maximum(3)[1] == [(-1, 0)]
    check_degrees()
    check_lines()
    # Six pair faces and a constant suffice.
    six = [FACES[e][j] for e in PAIRS for j in (0, 3)]
    assert spans([*six, *FACES[()]])
    assert not spans(six)
    # Eight pair faces suffice when all four corners of one pair are used.
    assert spans([*six[:4], *FACES[PAIRS[2]]])
    print("Nonconstant faces through size seven", check(7, False))
    print("Pairs through size eight without four on a required edge", check(8, True))
