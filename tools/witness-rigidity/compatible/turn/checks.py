"""Two-site controls for the sharp theorem with no mixed vertical term."""

from collections import Counter
from itertools import product

import numpy as np


WORDS = np.array(list(product(range(3), repeat=4)), dtype=np.int16)
SIGNS = WORDS[(WORDS[:, 0] * WORDS[:, 2]) % 3 != 0]
LEGAL = ((WORDS[:, 0] != 0) | (WORDS[:, 1] == 0)) & (
    (WORDS[:, 2] != 0) | (WORDS[:, 3] == 0)
)
BASE = np.array([1, 0, 1, 0])
TERMS = [(i, j) for i in range(4) for j in range(i, 4) if (i, j) != (1, 3)]
ROWS = np.array(list(product(range(3), repeat=len(TERMS))), dtype=np.int16)


def monomials(points):
    return np.stack([points[:, i] * points[:, j] for i, j in TERMS], axis=1)


def candidates(horizontal, vertical):
    # The linear part in displacements is the derivative at BASE.
    linear = np.array([horizontal, vertical, horizontal, vertical])
    z = SIGNS - BASE
    axes = [SIGNS * [1, 1, 0, 0], 0 * SIGNS + [0, 1, 0, 0],
            SIGNS * [0, 0, 1, 1], 0 * SIGNS + [0, 0, 0, 1]]
    data = []
    for v in axes:
        matrix = monomials(z + v) - monomials(z) - monomials(v)
        data.append((ROWS @ matrix.T + v @ linear) % 3)
    a, d, b, e = data
    # In a scalar projection, either one slot per site vanishes or
    # both sites have equal radial and proportional vertical readings.
    ok = ((a * d == 0) & (b * e == 0)) | ((a == b) & ((d == e) | (d + e == 3)))
    keep = np.flatnonzero(ok.all(axis=1))
    w = WORDS - BASE
    values = (ROWS[keep] @ monomials(w).T + w @ linear) % 3
    return np.stack([col[keep] for col in data], axis=1), values


def verify_reflections(table):
    def lookup(words):
        return table[(words % 3) @ [27, 9, 3, 1]]

    for c in SIGNS:
        same = lookup(c + WORDS) == lookup(c - WORDS)
        assert np.all(LEGAL[((c + WORDS) % 3) @ [27, 9, 3, 1]][same] ==
                      LEGAL[((c - WORDS) % 3) @ [27, 9, 3, 1]][same])


def examine():
    # The normal form at BASE is a paired block with independent directions.
    first, p = candidates(1, 0)
    second, q = candidates(0, 1)
    counts = Counter()
    neg = np.array([(-(i // 3) % 3) * 3 + (-i) % 3
                    for i in range(9)])
    for row, left in zip(first, p):
        a, d, b, e = (3 * row + second).transpose(1, 0, 2)
        single = ((a == 0) ^ (d == 0)) & ((b == 0) ^ (e == 0))
        u, v = np.maximum(a, d), np.maximum(b, e)
        single &= (u != v) & (u != neg[v])
        pair = (a == b) & ((d == e) | (d == neg[e]))
        pair &= (a != 0) & (d != 0) & (a != d) & (a != neg[d])
        for r in np.flatnonzero((single | pair).all(axis=1)):
            table = 3 * left + q[r]
            verify_reflections(table)
            counts["passes every reflection"] += 1
            mixed = set(table[LEGAL]) & set(table[~LEGAL])
            counts["separates"] += int(not mixed)
            counts["both sums zero gives a collision"] += int(
                np.any(table[[1, 2, 9, 10, 11, 18, 19, 20]] == table[0])
            )
    print("Coefficient pairs before filters", len(ROWS) ** 2)
    print("After scalar filters", len(first) * len(second))
    print(dict(counts))
    assert counts["passes every reflection"] > 0 and not counts["separates"]


def controls():
    x, y, u, v = WORDS.T
    fake = (x*x + u*u) % 3 * 3 + (x*v + u*y) % 3
    verify_reflections(fake)
    assert set(fake[LEGAL]) & set(fake[~LEGAL]) == {0}
    assert np.all((fake == 0) == ((x == 0) & (u == 0)))
    sharp = (y*y - x*x) % 3 * 3 + (v*v - u*u) % 3
    assert not set(sharp[LEGAL]) & set(sharp[~LEGAL])
    assert len(set(sharp[LEGAL])) == 4
    mixed = sharp * 3 + x*u % 3
    assert not set(mixed[LEGAL]) & set(mixed[~LEGAL])
    print("Legal image sizes of the three controls",
          [len(set(t[LEGAL])) for t in (fake, sharp, mixed)])


if __name__ == "__main__":
    examine()
    controls()
