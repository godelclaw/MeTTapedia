"""Check the first two plane variations of the Wilson one-loop logarithm.

This evaluates the homogeneous covariant-gauge trace with exact integer
matrix arithmetic. Its spherical quadrature is exact to degree nine.
The comparison with the lattice transverse determinant is analytic.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod

import numpy as np


AXES = range(4)
PLANES = tuple(combinations(AXES, 2))
E = np.eye(3, dtype=object)
ZERO = 0 * E
AD_I = np.array([[0, 0, 0], [0, 0, -2], [0, 2, 0]], dtype=object)
AD_J = np.array([[0, 0, 2], [0, 0, 0], [-2, 0, 0]], dtype=object)


def directions():
    # Coordinates are p/sqrt(r). Each orbit is uniform in signs and positions.
    for seed, mass in [
        ((1, 0, 0, 0), Q(-53, 960)),
        ((1, 1, 0, 0), Q(-1, 15)),
        ((1, 1, 1, 0), Q(27, 80)),
        ((1, 1, 1, 1), Q(2, 15)),
        ((2, 1, 0, 0), Q(125, 192)),
    ]:
        orbit = sorted(set(permutations(seed)))
        for v in orbit:
            choices = [(-x, x) if x else (0,) for x in v]
            for p in product(*choices):
                yield p, sum(x*x for x in p), mass / (len(orbit)*prod(map(len, choices)))


def check_moments():
    # Test every even monomial through degree eight. Odd moments vanish by signs.
    grid = list(directions())
    for powers in product(range(5), repeat=4):
        n = sum(powers)
        if n > 4:
            continue
        value = Q(prod(prod(range(1, 2*k, 2)) for k in powers),
                  prod(range(4, 4+2*n, 2)))
        got = sum(w * Q(prod(x**(2*k) for x, k in zip(p, powers)), r**n)
                  for p, r, w in grid)
        assert got == value, (powers, value, got)


def symbol(p, a, h, varied):
    """Use u = -i times the field parameter, leaving its fourth power unchanged.

    Sum the linearized curvature squares and the commutator variation.
    In the unvaried operator include the background gauge penalty.
    """
    rows = [[[ZERO.copy() for j in AXES] for i in AXES] for _ in range(3)]
    d = [[p[i] * E, a[i]] for i in AXES]
    for i, j in PLANES:
        if varied and h != (i, j):
            continue
        for b, c in ((i, j), (j, i)):
            for s, t in product(range(2), repeat=2):
                rows[s+t][b][b] += d[c][s] @ d[c][t]
                rows[s+t][b][c] -= d[c][s] @ d[b][t]
            rows[2][b][c] += a[b] @ a[c] - a[c] @ a[b]
    if not varied:
        for i, j in product(AXES, repeat=2):
            for s, t in product(range(2), repeat=2):
                rows[s+t][i][j] += d[i][s] @ d[j][t]
    return [np.block(row) for row in rows]


def coefficients(plane):
    a = [ZERO] * 4
    a[plane[0]], a[plane[1]] = AD_I, AD_J
    linear = np.zeros(6, dtype=object)
    quadratic = np.zeros((6, 6), dtype=object)
    for p, r, weight in directions():
        h0, h1, h2 = symbol(p, a, None, False)
        ident = np.eye(12, dtype=object)
        assert np.array_equal(h0, r * ident)
        # C[k] = r^(k+1) times coefficient k of the formal inverse.
        c = [ident, -h1]
        for k in range(2, 5):
            c.append(-c[k-1] @ h1 - r * c[k-2] @ h2)
        # The same scaling for H^(-1) times the variation in one plane.
        blocks = []
        for j, kind in enumerate(PLANES):
            delta = symbol(p, a, kind, True)
            blocks.append([sum(r**s * (c[k-s] @ delta[s])
                               for s in range(min(2, k)+1)) for k in range(5)])
            # The quartic coefficient is homogeneous of degree -4 in p.
            linear[j] += weight * Q(int(np.trace(blocks[j][4])), 2*r**3)
        for i, j in product(range(6), repeat=2):
            # Tr(A B) = sum(A * B.T), preserving the order of the factors.
            tr = sum(np.sum(blocks[i][k] * blocks[j][4-k].T) for k in range(5))
            quadratic[i, j] -= weight * Q(int(tr), 4*r**4)
    # Divide by the unperturbed angular coefficient for this test.
    return linear / Q(-176, 3), quadratic / Q(-176, 3)


def main():
    check_moments()
    mean = np.zeros((6, 6), dtype=object)
    print('Planes', PLANES)
    for plane in PLANES:
        row, form = coefficients(plane)
        print(plane, ' '.join(map(str, row)))
        for kind, slope in zip(PLANES, row):
            expected = (Q(18, 11) * (plane == kind)
                        - Q(7, 22) * len(set(plane) & set(kind)) + Q(1, 22))
            assert slope == expected, (plane, kind, slope, expected)
        assert np.array_equal(form, form.T)
        assert np.array_equal(2 * form.sum(axis=1), -row)
        mean += form * Q(1, 6)
    print('Quadratic term averaged over probes')
    for i, plane in enumerate(PLANES):
        print(plane, ' '.join(map(str, mean[i])))
        for j, kind in enumerate(PLANES):
            expected = [Q(1, 66), Q(-5, 176), Q(13, 132)][len(set(plane) & set(kind))]
            assert mean[i, j] == expected, (plane, kind, mean[i, j], expected)


if __name__ == '__main__':
    main()
