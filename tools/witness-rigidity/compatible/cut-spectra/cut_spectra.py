"""Exact cut spectra, standard Python 3.10 or later. Run without -O.

Writes a row per unordered balanced cut to standard output. Includes zero
rows in the one-way alphabet, including improper partial assignments.
Cubic8 and Cubic9 are distinguished by their numbers of pentagons.
"""

import csv
import sys
from itertools import combinations
from collections import Counter

TREE = [(0, i) for i in [1, 2, 3]] + [(i // 2 - 1, i) for i in range(4, 10)]
GRAPHS = {
    "Petersen": (
        10,
        [(i, (i + 1) % 5) for i in range(5)]
        + [(i, 5 + i) for i in range(5)]
        + [(i + 5, (i + 2) % 5 + 5) for i in range(5)],
    ),
    "Cubic8": (
        12,
        TREE
        + [
            (4, 6),
            (4, 8),
            (5, 7),
            (5, 9),
            (6, 10),
            (7, 11),
            (8, 11),
            (9, 10),
            (10, 11),
        ],
    ),
    "Cubic9": (
        12,
        TREE
        + [
            (4, 6),
            (4, 8),
            (5, 7),
            (5, 10),
            (6, 11),
            (7, 9),
            (8, 10),
            (9, 11),
            (10, 11),
        ],
    ),
}


def proper(n, edges):
    previous = [[] for _ in range(n)]
    for x, y in edges:
        previous[max(x, y)].append(min(x, y))

    def visit(row):
        i = len(row)
        if i == n:
            yield row
            return
        for c in range(3):
            if all(row[j] != c for j in previous[i]):
                yield from visit(row + bytes([c]))

    yield from visit(b"")


def table(col, A, B):
    rows = {}
    for c in col:
        x = bytes(c[i] for i in A)
        y = bytes(c[i] for i in B)
        rows.setdefault(x, set()).add(y)
    return rows


def smith(a):
    """Integer elementary operations on the entire nonzero support.

    Reduce the first column by Euclidean division, then the first row.
    When its positive pivot divides the remainder block, remove that
    invariant factor. Otherwise add an offending row and reduce again.
    The absolute pivot then decreases. Transposition preserves factors.
    """
    out = []
    while a and a[0]:
        col = next((j for j in range(len(a[0])) if any(r[j] for r in a)), None)
        if col is None:
            break
        if col:
            for r in a:
                r[0], r[col] = r[col], r[0]
        while True:
            i = min((i for i in range(len(a)) if a[i][0]), key=lambda i: abs(a[i][0]))
            a[i], a[0] = a[0], a[i]
            if a[0][0] < 0:
                a[0] = [-x for x in a[0]]
            p = a[0][0]
            for i in range(1, len(a)):
                if a[i][0]:
                    q = a[i][0] // p
                    a[i] = [x - q * y for x, y in zip(a[i], a[0])]
            if any(r[0] for r in a[1:]):
                continue
            if any(x % p for x in a[0]):
                a = list(map(list, zip(*a)))
                continue
            # Since the column is clear, clearing the first row by
            # column operations leaves the trailing submatrix unchanged.
            if p > 1:
                offender = next((r for r in a[1:] if any(x % p for x in r)), None)
                if offender:
                    a[0] = [x + y for x, y in zip(a[0], offender)]
                    a = list(map(list, zip(*a)))
                    continue
            out.append(p)
            a = [r[1:] for r in a[1:]]
            break
    assert all(v % u == 0 for u, v in zip(out, out[1:]))
    return out


def validate(n, edges):
    adj = [set() for _ in range(n)]
    for x, y in edges:
        assert x != y and y not in adj[x]
        adj[x].add(y)
        adj[y].add(x)
    assert all(len(s) == 3 for s in adj)

    def cycles(p, k):
        if len(p) == k:
            return int(p[0] in adj[p[-1]])
        return sum(cycles(p + [z], k) for z in adj[p[-1]] if z not in p)

    assert all(not cycles([v], k) for v in range(n) for k in (3, 4))
    return sum(cycles([v], 5) for v in range(n)) // 10


def join(xs):
    return " ".join(map(str, xs))


def main():
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(
        [
            "graph",
            "A",
            "B",
            "cut_size",
            "cross_edges",
            "boundary_A",
            "boundary_B",
            "messages_A",
            "messages_B",
            "rank_Q",
            "rank_F2",
            "rank_F3",
            "rank_F5",
            "units",
            "nonunit_invariant_factors",
        ]
    )
    for name, (n, edges) in GRAPHS.items():
        assert validate(n, edges) == dict(Petersen=12, Cubic8=8, Cubic9=9)[name]
        col = list(proper(n, edges))
        assert len(col) == dict(Petersen=120, Cubic8=288, Cubic9=264)[name]
        hist = Counter()
        for sides in combinations(range(1, n), n // 2 - 1):
            A = (0,) + sides
            B = tuple(i for i in range(n) if i not in A)
            cut = sorted(
                (x, y) if x in A else (y, x) for x, y in edges if (x in A) != (y in A)
            )
            rows = table(col, A, B)
            assert sum(map(len, rows.values())) == len(col)
            cols = {}
            for x, s in rows.items():
                for y in s:
                    cols.setdefault(y, set()).add(x)
            left = len(set(map(frozenset, rows.values()))) + int(
                len(rows) < 3 ** len(A)
            )
            right = len(set(map(frozenset, cols.values()))) + int(
                len(cols) < 3 ** len(B)
            )
            d = smith([[int(y in s) for y in cols] for s in rows.values()])
            ranks = [len(d)] + [sum(v % p != 0 for v in d) for p in (2, 3, 5)]
            assert ranks[0] <= min(left, right)
            more = tuple(v for v in d if v > 1)
            hist[more] += 1
            out.writerow(
                [
                    name,
                    join(A),
                    join(B),
                    len(cut),
                    join("%d-%d" % e for e in cut),
                    len({x for x, y in cut}),
                    len({y for x, y in cut}),
                    left,
                    right,
                    *ranks,
                    d.count(1),
                    join(more),
                ]
            )
        print(name, sum(hist.values()), dict(hist), file=sys.stderr)


if __name__ == "__main__":
    main()
