"""Evaluate the ternary counting bound on every normalized plane pencil."""

from collections import Counter
from itertools import product

import numpy as np


def grid(n):
    return np.array(list(product(range(3), repeat=n)), dtype=np.int16)


def reduce_weights(w, n):
    """At each prefix two labels retain at least the largest and smallest weights."""
    for _ in range(n):
        triples = w.reshape(len(w), -1, 3)
        w = triples.max(axis=2) + triples.min(axis=2)
    return w[:, 0]


def check(n):
    x = grid(n)
    lines = np.array([[1, 0], [1, 1], [1, 2], [0, 1]], dtype=np.int16)
    matrices = grid(4).reshape(-1, 2, 2)
    a, b, c, d = matrices.reshape(-1, 4).T
    rank = (matrices != 0).any(axis=(1, 2)).astype(np.int16)
    rank += (a*d - b*c) % 3 != 0
    sizes = 3**rank
    invariant = np.ones((81, 4), dtype=bool)
    for i, (s, t) in enumerate(lines):
        invariant[:, i] = ((a*s+b*t)*t-(c*s+d*t)*s) % 3 == 0
    bounds = Counter()
    sharp = Counter()
    for start in range(0, 81**n, 4096):
        keys = np.arange(start, min(start + 4096, 81**n))
        js = keys[:, None] // (81**np.arange(n)) % 81
        coeff = matrices[js].reshape(-1, n, 4)
        irreducible = ~invariant[js].all(axis=1).any(axis=1)
        entries = np.einsum("pi,nij->npj", x, coeff)
        indices = ((entries + [1, 0, 0, 1]) % 3) @ [27, 9, 3, 1]
        w = sizes[indices]
        bound = reduce_weights(w, n)
        assert np.all(bound >= 2**(n+2))
        bounds.update(zip(irreducible.tolist(), bound.tolist()))
        # Test fixed field factors separately. Group by the two scalar readings.
        codes = ((x + x*x) % 3 // 2) @ (2**np.arange(n))
        total = sum(w[:, codes == j].max(axis=1) for j in range(2**n))
        assert np.all(total >= bound)
        sharp.update(zip(irreducible.tolist(), total.tolist()))
    for kind in (False, True):
        for name, result in (("adaptive", bounds), ("fixed", sharp)):
            rows = {b: f for (i, b), f in result.items() if i == kind}
            if rows:
                print(n, kind, name, sum(rows.values()), min(rows), rows[min(rows)])


if __name__ == "__main__":
    for length in (1, 2, 3):
        check(length)
