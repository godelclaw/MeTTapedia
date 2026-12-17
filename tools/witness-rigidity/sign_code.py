"""Synthesize a Boolean affine extension of a signed ternary table.

Inputs are a bit count and a dictionary from bit masks to nonzero signs
modulo three. A successful answer gives F3 affine rows, constant first.
Failure returns a subset witnessing a parity inconsistency on every legal
row. The library search can be exponential in the affine dimension.
"""
from typing import NamedTuple


def read(row, x):
    return (row[0] + sum(c for i, c in enumerate(row[1:]) if x >> i & 1)) % 3


def adjust(row, c, u):
    return tuple((a+c*b) % 3 for a, b in zip(row, u))


def readings(n, points):
    """One representative for each Boolean restriction of an affine form."""
    kernel = [tuple(int(i == j) for j in range(n+1)) for i in range(n+1)]
    candidates = [(0,)*(n+1)]
    for x in points:
        u = next((k for k in kernel if read(k, x)), None)
        if u is None:
            candidates = [a for a in candidates if read(a, x) != 2]
            continue
        kernel.remove(u)
        u = tuple(c*read(u, x) % 3 for c in u)
        kernel = [adjust(k, -read(k, x), u) for k in kernel]
        candidates = [adjust(a, v-read(a, x), u) for a in candidates for v in (0, 1)]
    return candidates


class Extension(NamedTuple):
    rows: tuple

    def word(self, n, x):
        out = x
        for i, row in enumerate(self.rows):
            y = read(row, x)
            if y == 2:
                raise ValueError("outside Boolean domain")
            out |= y << (n+i)
        return out


class Obstruction(NamedTuple):
    points: tuple


def synthesise(n, table, copies_only=False):
    """The signs are the desired parity-twisted masses on the original words."""
    points = tuple(sorted(table))
    if n < 0 or any(x < 0 or x >> n or not table[x] % 3 for x in points):
        raise ValueError("expected n-bit inputs and nonzero ternary signs")
    if copies_only:
        rows = [tuple(int(i == j) for j in range(n+1)) for i in range(n+1)]
    else:
        rows = readings(n, points)

    # Solve the binary system row by row. Keep combinations of the input
    # equations, so an inconsistent zero row gives a checkable subset.
    pivots = {}
    for i, x in enumerate(points):
        left = sum(read(a, x) << j for j, a in enumerate(rows))
        right = (table[x] % 3 == 2) ^ (x.bit_count() & 1)
        subset = 1 << i
        while left:
            pivot = left.bit_length()-1
            if pivot not in pivots:
                pivots[pivot] = left, right, subset
                break
            u, v, w = pivots[pivot]
            left, right, subset = left ^ u, right ^ v, subset ^ w
        if not left and right:
            return Obstruction(tuple(y for j, y in enumerate(points) if subset >> j & 1))

    take = 0
    for j in sorted(pivots):
        u, v, _ = pivots[j]
        if (take & u).bit_count() % 2 != v:
            take |= 1 << j
    return Extension(tuple(row for j, row in enumerate(rows) if take >> j & 1))
