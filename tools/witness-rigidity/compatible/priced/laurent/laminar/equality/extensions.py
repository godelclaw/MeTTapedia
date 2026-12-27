"""Check every two-column extension of all small Boolean affine circuits."""

from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb
import sympy as s


def census(a):
    field = (0, 2, 3, 5)
    corners = list(product((0, 1), repeat=a - 1))
    D = s.ones(1, len(corners)).col_join(s.Matrix(corners).T)
    verts = range(D.cols)
    r = a + 1
    dets = {J: int(D[:, J].det()) for J in combinations(verts, a)}
    counts = []
    for p in field:
        bases = {J for J, x in dets.items() if (x % p if p else x)}
        targets = [
            J
            for J in combinations(verts, r)
            if all(S in bases for S in combinations(J, a))
        ]

        @lru_cache(maxsize=None)
        def spans(S):
            # Ignore multiplicities after forming each r-selection.
            return any(T in bases for T in combinations(S, a))

        def valid(J, x, y):
            # A selection using at most one extra column already contains a basis.
            return all(
                spans(tuple(sorted(set(S) | {x, y}))) for S in combinations(J, a - 1)
            )

        good = 0
        seen = 0
        first = None
        for J in targets:
            for x, y in combinations_with_replacement(verts, 2):
                seen += 1
                if valid(J, x, y):
                    good += 1
                    if first is None:
                        first = (J, x, y)
        assert seen == len(targets) * comb(len(corners) + 1, 2)
        assert p != 2 or good == 0
        counts.append((len(targets), good))
        if first:
            J, x, y = first
            # Verify the witness by direct ranks of all column selections.
            for S in combinations(J + (x, y), r):
                M = D[:, S]
                if p:
                    assert any(M[:, T].det() % p for T in combinations(range(r), a))
                else:
                    assert M.rank() == a
        print(a, p, len(targets), seen, good, first, flush=True)
    return counts


if __name__ == "__main__":
    assert census(3) == [(1, 0)] * 4
    assert census(4) == [(8, 24), (0, 0), (8, 24), (8, 24)]
    assert census(5) == [(1088, 9600), (448, 0), (912, 6720), (1088, 9600)]
