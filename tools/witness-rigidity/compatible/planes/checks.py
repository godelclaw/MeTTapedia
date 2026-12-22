"""Exhaustive plane counts, including two families outside the ideal theorem."""

from itertools import product

import numpy as np


def grid(m):
    return np.array(list(product(range(3), repeat=m)), dtype=np.int16)


def colors(table):
    codes = table % 3 @ (3**np.arange(table.shape[1]))
    return [np.flatnonzero(codes == k) for k in np.unique(codes)]


def local():
    # The matrix index uses row-major digits, first entry least significant.
    matrices = grid(4)[:, ::-1].reshape(81, 2, 2)
    plane = grid(2)
    x, y = plane.T
    squares = np.stack((x*x, x*y, y*y), axis=1)
    sizes = {}
    minima = {}
    for terms in grid(6).reshape(-1, 3, 2):
        q = (squares @ terms) % 3
        key = tuple(terms.flat)
        sizes[key] = np.array([len(colors(q + plane @ m.T)) for m in matrices])
        a, b = terms.T
        rank = 0 if not terms.any() else 1
        if any((a[i]*b[j]-a[j]*b[i]) % 3 for i, j in [(0, 1), (0, 2), (1, 2)]):
            rank = 2
        minima[rank] = min(minima.get(rank, 9), sizes[key].min())
    assert minima == {0: 1, 1: 2, 2: 4}
    print("minimum by square span dimension", *(int(minima[i]) for i in range(3)))
    return np.stack([sizes[key] for key in [(0, 0, 0, 0, 0, 0),
                                         (0, 0, 0, 0, 1, 0),
                                         (1, 0, 0, 0, 0, 0)]])


def trial(sizes, m, kind):
    inputs = grid(m)
    base = inputs + inputs*inputs
    if kind == "dual":
        base[:, 1] = (1-inputs[:, 0])*inputs[:, 1]
    if kind == "nine":
        a, b, c = inputs.T
        base = np.stack([a+a*b-a*c, b+a*b-b*c, c+c*c], axis=-1)
    fibers = colors(base)
    best = [9*len(fibers)] * 3
    for start in range(0, 81**m, 1024):
        t = np.arange(start, min(start+1024, 81**m))
        digits = (t[:, None] // (3**np.arange(4*m)) % 3).astype(np.int16)
        # Each of the four entries of A(x) - I is a free linear form.
        matrices = np.einsum("pi,nij->npj", inputs, digits.reshape(-1, m, 4))
        indices = ((matrices + [1, 0, 0, 1]) % 3) @ [1, 3, 9, 27]
        for j, lookup in enumerate(sizes):
            score = lookup[indices]
            count = sum(score[:, u].max(axis=1) for u in fibers)
            best[j] = min(best[j], int(count.min()))
    print(m, kind, len(fibers), *best)
    assert min(best) >= 2**(m+2)


if __name__ == "__main__":
    table = local()
    for dimension in (2, 3):
        for name in (("diag", "dual", "nine") if dimension == 3 else ("diag", "dual")):
            trial(table, dimension, name)
