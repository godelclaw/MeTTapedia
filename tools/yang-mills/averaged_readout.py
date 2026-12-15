"""Finite tests for the two-step Maxwell response and a last-site gauge change.

The two small linear solves and the sine transform only suggest test vectors.
The inequalities use integer differences, integer translates and exact sums.
"""

from fractions import Fraction
from itertools import combinations

import numpy as np
from scipy.fft import dstn, idstn
from scipy.sparse.linalg import LinearOperator, cg

AXES = range(4)
FACES = list(combinations(AXES, 2))
TRIPLES = list(combinations(AXES, 3))
if not __debug__:
    raise RuntimeError("The certificates require Python assertions")


def diff(u, i):
    v = np.roll(u, -1, axis=i)
    v.swapaxes(0, i)[-1] = 0
    return v - u


def adj(u, i):
    v = np.roll(u, 1, axis=i)
    v.swapaxes(0, i)[0] = 0
    return v - u


def curl(v):
    return np.array([diff(v[j], i) - diff(v[i], j) for i, j in FACES])


def boundary(f):
    v = np.zeros((4, *f.shape[1:]), dtype=f.dtype)
    for a, (i, j) in zip(f, FACES):
        v[j] += adj(a, i)
        v[i] -= adj(a, j)
    return v


def average(v, i, a, b):
    return (a + 2 * b) * v + b * (diff(v, i) + adj(v, i))


def trial_form(f):
    v = boundary(f)
    j = np.array([32 * x + average(x, i, 6, 1) for i, x in enumerate(v)])
    edge = 32 * curl(j)
    return edge + np.array(
        [average(average(a, i, 44, 10), j, 44, 10) for (i, j), a in zip(FACES, f)]
    )


def solve(op, rhs):
    mat = LinearOperator(
        (rhs.size,) * 2,
        matvec=lambda a: op(a.reshape(rhs.shape)).reshape(-1),
        dtype=float,
    )
    try:
        x, _ = cg(mat, rhs.reshape(-1), rtol=1e-10)
    except TypeError:
        x, _ = cg(mat, rhs.reshape(-1), tol=1e-10)
    return np.rint(10**6 * x.reshape(rhs.shape)).astype(np.int64)


def propose():
    v = np.zeros((4, 5, 5, 5, 5))
    v[0, 2, 2, 2, 2] = 1
    f = solve(trial_form, curl(v) * 4096)
    u = solve(lambda x: sum(-diff(x, i) - adj(x, i) for i in AXES), adj(v[0], 0))
    return f, u


def grow(a, axes, factor, size, offset):
    """Integer numerator of the adjoint translated-cell block."""
    v = np.zeros((size,) * 4, dtype=np.int64)
    v[(slice(offset, offset + factor * len(a), factor),) * 4] = a
    for j in (*AXES, *axes):
        v[:] = sum(np.roll(v, t, j) for t in range(factor))
    return v


def terms(i, j, k):
    return [
        (i, FACES.index((j, k)), 1),
        (j, FACES.index((i, k)), -1),
        (k, FACES.index((i, j)), 1),
    ]


def adjustment(b):
    # Approximate the optimal correction by boundaries of three-cells.
    side = 25
    cell = 2 - 2 * np.cos(np.pi * (np.arange(side) + 1) / (side + 1))
    spectrum = sum(cell.reshape([side if k == j else 1 for k in AXES]) for j in AXES)
    rows = []
    for triple in TRIPLES:
        d = sum(sign * diff(b[f], i) for i, f, sign in terms(*triple))
        interior = d[(slice(1, -1),) * 4]
        s = idstn(dstn(interior, type=1) / spectrum, type=1)
        rows.append(np.rint(s).astype(np.int64))
    return np.array(rows)


def bounded(x, dims, cap):
    assert x.dtype == np.int64 and x.shape == dims
    assert -cap <= int(x.min()) and int(x.max()) <= cap


def square(x):
    # The only reduction in machine integers is over one short row.
    assert -(10**8) <= int(x.min()) and int(x.max()) <= 10**8
    assert x.shape[-1] <= 27
    return sum(map(int, (x * x).sum(axis=-1).ravel()))


def main():
    f, u = propose()
    bounded(f, (6, 5, 5, 5, 5), 2 * 10**6)
    bounded(u, (5,) * 4, 2 * 10**6)
    # Differences, convolution by at most 4^6 translates and the
    # adjustment are all bounded by 10^11 before squaring.
    j = boundary(np.pad(f, ((0, 0), *(4 * [(1, 1)]))))
    entry = int(j[0, 3, 3, 3, 3])
    c = 16384 * square(j)
    for i, x in enumerate(j):
        c += 64 * square(grow(x, (i,), 2, 15, 0))
    b = np.array([grow(a, axes, 4, 27, 2) for a, axes in zip(f, FACES)])
    h = adjustment(b)
    bounded(h, (4, 25, 25, 25, 25), 10**8)
    for a, triple in zip(h, TRIPLES):
        for i, k, s in terms(*triple):
            b[k] -= s * adj(np.pad(a, 1), i)
    c += square(b)
    assert c > 0 and 10000 * 32768 * entry**2 > 10709 * c
    print("current, scaled energy", entry, c)
    print("kinetic lower bound in millionths", 32768 * 10**6 * entry**2 // c)

    v = np.pad(u, 1)
    t = int(diff(v, 0)[3, 3, 3, 3])
    r = sum(square(diff(v, i)) for i in AXES) - t * t
    assert 0 < 1000 * r < 3009 * t * t
    print("site difference, energy off the selected edge", t, r)
    print("gauge upper bound in millionths", 10**6 * r // t**2 + 1)


    # Put the tested link on axis three. In a six-face configuration
    # at most two of the crossing links for the incoming edge on each
    # axis are marked. Use this weaker count also on the defect axis.
    v = v.swapaxes(0, 3)
    assert int(diff(v, 3)[3, 3, 3, 3]) == t
    weighted = Fraction()
    for i in AXES:
        d = diff(v, i)
        a = [3] * 4
        a[i] -= 1
        back = int(d[tuple(a)]) ** 2
        rest = square(d) - back - (t**2 if i == 3 else 0)
        free = 2**i
        weighted += Fraction(64 * rest, 64 + free)
        weighted += Fraction(64 * back, 64 + max(0, free - 2))
    assert weighted < Fraction(2885, 1000) * t**2
    print("weighted gauge bound in millionths", 10**6 * weighted // t**2 + 1)


if __name__ == "__main__":
    main()
