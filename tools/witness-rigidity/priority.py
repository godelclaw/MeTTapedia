"""Named constraints with smaller names taking precedence.

summary takes IDs and a mapping from IDs to blocks of integer rows.
Rows within a block must have the same dimension as all other rows.
A state is a column over F_p. A block fails if a row pairs nontrivially
with the state. States may be restricted to any subset, e.g. monomial
evaluation vectors on Boolean words.
"""

from itertools import islice


def core(names, states, fails, k):
    """Least subfamily preserving the first k failures on each state."""
    if k < 0:
        raise ValueError("negative count")
    ids = sorted(set(names))
    return {i for x in states for i in islice((i for i in ids if fails(i, x)), k)}


class Basis:
    """Forward elimination over a prime field."""

    def __init__(self, p):
        if p < 2:
            raise ValueError("expected a prime")
        self.p = p
        self.pivots = {}

    def add(self, row):
        p = self.p
        v = [a % p for a in row]
        for j, a in enumerate(v):
            if not a:
                continue
            if j not in self.pivots:
                b = pow(a, -1, p)
                self.pivots[j] = tuple(b * x % p for x in v)
                return True
            u = self.pivots[j]
            for t in range(j, len(v)):
                v[t] = (v[t] - a * u[t]) % p
        return False


def ordered(stream, k, p=3):
    """Yield the selected IDs from a strictly increasing stream of (ID, rows).

    The caller supplies a prime p. The k elimination passes run in parallel
    on a single scan. A name enters only its first accepting pass. Every row
    in the block updates that pass, including rows after the first pivot.
    """
    if k < 0:
        raise ValueError("negative count")
    if k == 0:
        return
    passes = [Basis(p) for _ in range(k)]
    width = None
    first = True
    previous = None
    for name, rows in stream:
        if not first and not previous < name:
            raise ValueError("names must increase strictly")
        first, previous = False, name
        rows = [tuple(row) for row in rows]
        for row in rows:
            if width is None:
                width = len(row)
            if width != len(row):
                raise ValueError("inconsistent row dimensions")
        for basis in passes:
            changed = False
            for row in rows:
                changed |= basis.add(row)
            if changed:
                yield name
                break


def summary(names, blocks, k, p=3):
    """Merge by calling summary on the union of retained IDs, reusing blocks."""
    return set(ordered(((i, blocks[i]) for i in sorted(set(names))), k, p))
