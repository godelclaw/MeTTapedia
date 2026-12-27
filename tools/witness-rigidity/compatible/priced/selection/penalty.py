"""Direct checks of the worst cost of choosing a replacement early.

Rows are witnesses and columns are continuations. Row zero is the
original witness. All other rows are eligible replacements. Infinity
marks an unavailable entry. Only the original row must be live.
"""

from collections import Counter
from itertools import product
from math import inf


def tables(rows, cols, alphabet):
    for entries in product(alphabet, repeat=rows * cols):
        if min(entries[:cols]) < inf:
            yield tuple(entries[j : j + cols] for j in range(0, len(entries), cols))


def gaps(table):
    row, *rivals = table
    return tuple(tuple(b - a for a, b in zip(row, r) if a < inf) for r in rivals)


def tests(table):
    """Choose one column, then measure its worst missed comparison."""
    g = gaps(table)
    return min(
        max((max(r) - r[x] for r in g if r[x] < inf), default=0)
        for x in range(len(g[0]))
    )


def assignments(table):
    """Enumerate assignments of continuations to rivals.

    For any assignment, make each used rival as expensive as possible
    while still matching the original on its assigned inputs. Unused
    rivals may be made arbitrarily expensive. Any adaptive cover can
    be tightened to one of these assignments without reducing the loss.
    """
    g = gaps(table)
    choices = [[v for v, r in enumerate(g) if r[x] < inf] for x in range(len(g[0]))]
    worst = 0
    for assignment in product(*choices):
        threshold = {}
        for x, v in enumerate(assignment):
            threshold[v] = max(threshold.get(v, -inf), g[v][x])
        best = min(max(g[v]) - b for v, b in threshold.items())
        worst = max(worst, best)
    return worst


def tensor(a, b):
    return tuple(tuple(s + t for s in r for t in c) for r in a for c in b)


def saving(g, u):
    before = min(max(row) + v for row, v in zip(g, u))
    after = max(min(t + v for t, v in zip(col, u)) for col in zip(*g))
    return before - after


def check_tables():
    count = Counter()
    for table in tables(3, 3, (0, 1, inf)):
        c = assignments(table)
        assert tests(table) == c
        count[c] += 1
    print("Partial 3 by 3 tables by cost", dict(sorted(count.items())))
    n = 0
    for table in tables(3, 3, (0, 1, 2)):
        g = gaps(table)
        c = assignments(table)
        assert c == tests(table) == saving(g, tuple(-max(r) for r in g))
        # Two shifts matter only through their difference in [-4,4].
        assert c == max(saving(g, (0, u)) for u in range(-4, 5))
        n += 1
    print("Full tables with all relative offsets", n)


def check_composition():
    cases = [(t, assignments(t)) for t in tables(2, 2, (0, 1, inf))]
    n = 0
    for (a, x), (b, y) in product(cases, repeat=2):
        table = tensor(a, b)
        assert assignments(table) == tests(table) == x + y
        n += 1
    print("Independent partial products", n)
    left = ((0, 0), (0, 1))
    right = ((0, 0), (1, 0))
    table = tensor(left, right)
    shared = tuple((row[0], row[3]) for row in table)
    assert assignments(table) == 0 and assignments(shared) == 1
    # Coupling the continuations can also reduce the loss.
    left = ((0, 0), (0, 1), (1, 0))
    table = tensor(left, left)
    assert assignments(table) == 2
    assert assignments(tuple((row[0],) for row in table)) == 0
    # A nonrectangular rival set can destroy additivity with full projections.
    diagonal = tuple(table[i] for i in (0, 4, 8))
    assert assignments(diagonal) == 1


def check_noise():
    flat = ((1, 1), (1, 1), (5, 1))
    moved = ((2, 0), (0, 2), (6, 0))
    assert assignments(flat) == 0 and assignments(moved) == 4
    n = 0
    for t in tables(3, 2, (0, 1, 2)):
        value = assignments(t)
        for delta in product((-1, 1), repeat=6):
            changed = tuple(
                tuple(a + delta[i * 2 + j] for j, a in enumerate(r))
                for i, r in enumerate(t)
            )
            assert abs(assignments(changed) - value) <= 4
            n += 1
    print("Unit perturbations", n)


def order_controls():
    """Compare every minimal menu and the chain bound, by enumeration."""
    n = 0
    cases = 0
    indices = range(3)
    menus = [frozenset(i for i in indices if (m >> i) & 1) for m in range(8)]

    def adequate(table, s, d):
        return all(
            min((table[v][x] for v in d), default=inf) <= table[w][x]
            for x in indices
            for w in s
        )

    for t in tables(3, 3, (0, 1, inf)):
        if any(min(r) == inf for r in t):
            continue
        normalized = {tuple(a - min(row) for a in row) for row in t}
        if len(normalized) != 3:
            continue
        if any(tests((row,) + t[:i] + t[i + 1 :]) for i, row in enumerate(t)):
            continue
        n += 1
        for offsets in product((-1, 0, 1), repeat=2):
            shifted = tuple(
                tuple(a + u for a in row) for row, u in zip(t, (0,) + offsets)
            )
            le = {
                (v, w) for v in indices for w in indices if adequate(shifted, {w}, {v})
            }
            width = 0
            for s in menus:
                least = frozenset(
                    w for w in s if all(w == v or (v, w) not in le for v in s)
                )
                assert adequate(shifted, s, least)
                assert all(
                    least <= d for d in menus if d <= s and adequate(shifted, s, d)
                )
                width = max(width, len(least))
            colors = min(
                len(set(c))
                for c in product(indices, repeat=3)
                if all(
                    c[v] != c[w] or (v, w) in le or (w, v) in le
                    for v, w in product(indices, repeat=2)
                )
            )
            assert colors == width
            cases += 1
    print("Complete separated tables and offsets", n, cases)


if __name__ == "__main__":
    check_tables()
    check_composition()
    check_noise()
    order_controls()
