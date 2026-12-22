"""Check the anisotropic derivative of the Wilson one-loop logarithm.

This evaluates the homogeneous covariant-gauge trace with exact integer
matrix arithmetic. Its spherical quadrature is exact to degree seven.
The comparison with the lattice transverse determinant is analytic.
"""
from fractions import Fraction as Q
from itertools import combinations, product

import numpy as np


AXES = range(4)
PLANES = tuple(combinations(AXES, 2))
E = np.eye(3, dtype=object)
ZERO = 0 * E
AD_I = np.array([[0, 0, 0], [0, 0, -2], [0, 2, 0]], dtype=object)
AD_J = np.array([[0, 0, 2], [0, 0, 0], [-2, 0, 0]], dtype=object)


def directions():
    # Coordinates are p/sqrt(r). Each orbit is uniform in signs and positions.
    for p in product((-1, 0, 1), repeat=4):
        r = sum(x*x for x in p)
        if r in (1, 2, 4):
            yield p, r, Q(1, 48)


def check_moments():
    # Sign and permutation symmetry reduce the tests to even partitions.
    for powers, value in [
        ([], 1), ([1], Q(1, 4)), ([2], Q(1, 8)), ([1, 1], Q(1, 24)),
        ([3], Q(5, 64)), ([2, 1], Q(1, 64)), ([1, 1, 1], Q(1, 192)),
    ]:
        got = sum(weight / r**sum(powers) for p, r, weight in directions()
                  if all(p[:len(powers)]))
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
    sums = [Q(0) for _ in PLANES]
    for p, r, weight in directions():
        h0, h1, h2 = symbol(p, a, None, False)
        ident = np.eye(12, dtype=object)
        assert np.array_equal(h0, r * ident)
        # C[k] = r^(k+1) times coefficient k of the formal inverse.
        c = [ident, -h1]
        for k in range(2, 5):
            c.append(-c[k-1] @ h1 - r * c[k-2] @ h2)
        for j, kind in enumerate(PLANES):
            delta = symbol(p, a, kind, True)
            tr = sum(r**k * np.trace(c[4-k] @ delta[k]) for k in range(3))
            # The quartic coefficient is homogeneous of degree -4 in p.
            sums[j] += weight * Q(int(tr), 2*r**3)
    # Divide by the unperturbed angular coefficient for this test.
    return [cost / Q(-176, 3) for cost in sums]


def main():
    check_moments()
    matrix = [coefficients(plane) for plane in PLANES]
    print('Planes', PLANES)
    for plane, row in zip(PLANES, matrix):
        print(plane, ' '.join(map(str, row)))
        for kind, slope in zip(PLANES, row):
            expected = (Q(18, 11) * (plane == kind)
                        - Q(7, 22) * len(set(plane) & set(kind)) + Q(1, 22))
            assert slope == expected, (plane, kind, slope, expected)


if __name__ == '__main__':
    main()
