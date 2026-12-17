"""Finite checks for the three Wilson readings in Appendix T.

Run python3 averaged_triangle.py with NumPy from this directory.
Exact tests use rational arithmetic. The numerical test uses the periodic
linear Maxwell projection at unit mesh. It measures absolute sums and is
independent of the nonlinear comparison in the paper.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial, prod

import numpy as np


def pairings(slots):
    if not slots:
        yield ()
    for i, v in enumerate(slots[1:], 1):
        for rest in pairings(slots[1:i] + slots[i+1:]):
            yield ((slots[0], v),) + rest


def split(n, lines, deleted=None):
    seen = {0}
    for _ in range(n):
        for i, (a, b) in enumerate(lines):
            if i != deleted and (a in seen or b in seen):
                seen.update((a, b))
    return min(len(seen), n-len(seen))


def hermite(degrees):
    """Connected Wick contractions of normal powers divided by factorials."""
    n = len(degrees)
    slots = [i for i, d in enumerate(degrees) for _ in range(d)]
    edges = Counter()
    for lines in pairings(slots):
        if any(a == b for a, b in lines) or split(n, lines):
            continue
        bridges = tuple(sorted(filter(None, (split(n, lines, i)
                                             for i in range(len(lines))))))
        edges[tuple(sorted(lines)), bridges] += Q(1, prod(map(factorial, degrees)))
    return edges


def connected_checks():
    triangle = ((0, 1), (0, 2), (1, 2))
    assert hermite((2, 2, 2)) == {(triangle, ()): 1}
    shapes = hermite((2, 3, 2, 3))
    singular = ((0, 1), (0, 1), (1, 3), (2, 3), (2, 3))
    assert shapes[singular, (2,)] == Q(1, 4)
    for (lines, bridges), coeff in sorted(shapes.items()):
        cross = sum(a < 2 <= b for a, b in lines)
        if cross == 1:
            assert lines == singular and bridges == (2,)
        else:
            assert cross >= 3
        assert 1 not in bridges
        print("Wick", coeff, lines, "cross", cross, "bridge splits", bridges)

    # Count by the separating lines that can be chosen on each unique leg.
    totals = Counter()
    for n in (3, 4):
        for d in product((1, 2, 3), repeat=n):
            if sum(d) % 2:
                continue
            for edges, cuts in hermite(d):
                sums = [sum((-1)**k for k in range(len(active)+1)
                            for _ in combinations(active, k))
                        for active in (tuple(c for c in cuts if c == 1), cuts)]
                assert sums[1] == (not cuts)
                if n == 3:
                    assert sums[0] == sums[1]
                totals[n, "seen"] += 1
                totals[n, "missed"] += sums[0] - sums[1]
    print("labeled Wick graphs", dict(totals))
    assert (totals[3, "seen"], totals[3, "missed"]) == (13, 0)
    assert (totals[4, "seen"], totals[4, "missed"]) == (116, 12)


def ordered_triangle():
    # The covariance is the Gram matrix of rows on a shared Gaussian space.
    # The last two coordinates are omitted when fitting against the first four.
    l = np.array([[[1, 2, 1, 0, 2, 1], [1, -1, 2, 1, 1, -1]],
                  [[3, 1, 1, -2, 0, 1], [1, 2, 0, 1, -1, 2]],
                  [[1, 0, 2, -2, -1, 1], [2, -1, 1, 0, 2, 0]]], dtype=object)
    b = np.array([[1, 3], [2, -1], [4, 1]], dtype=object)
    c = [l[i] @ l[(i+1) % 3].T for i in range(3)]
    loop = (c[0] @ c[1] @ c[2]).trace()
    wrong = (c[0] @ c[2] @ c[1]).trace()
    assert loop != wrong
    for keep in (0, 4, 6):
        a = np.array([v @ m for v, m in zip(b, l)])
        a[:, :keep] = 0
        chains = [(l[i] @ a[i-1]) @ (l[i] @ a[(i+1) % 3]) for i in range(3)]
        wick = 0
        for orders in product((1, 2), repeat=3):
            terms = [[(x, Q(1, 2)) for x in l[i]] if d == 2 else [(a[i], 1)]
                     for i, d in enumerate(orders)]
            for choice in product(*terms):
                slots = [(i, u) for i, (u, _) in enumerate(choice) for _ in range(orders[i])]
                for pairs in pairings(slots):
                    if all(i != j for (i, _), (j, _) in pairs):
                        wick += prod(h for _, h in choice)*prod(x @ y for (_, x), (_, y) in pairs)
        assert wick == loop + sum(chains)
        print("projected directions", keep, "trace", loop, "wrong order", wrong,
              "open terms", chains, "total", wick)


def posterior():
    """Exact finite Markov check of the two- and three-copy updates."""
    def array(a, divisor):
        return np.array(a, dtype=object)*Q(1, divisor)

    weights = array([1, 2, 1], 4)
    k = array([[6, 3, 1], [3, 5, 2], [1, 2, 7]], 10)
    r = array([[2, 1, 2, 1], [1, 1, 3, 1], [1, 2, 1, 2]], 6)
    latent = array([-3, 0, 3], 1)
    var = weights @ (latent**2)

    def post(w, s):
        return (w[:, None]*s / (w @ s)).T
    direct = post(weights, k @ r)
    first, second = post(weights, k), post(weights @ k, r)
    assert np.array_equal(direct, second @ first)
    gram = np.outer(latent, latent)/var
    paths = np.outer(latent, latent)[:, :, None]*(latent**2)[None, None, :]/var**2

    def advance(t, kernel):
        value = kernel
        for _ in range(kernel.ndim):
            value = np.tensordot(value, t.T, axes=([0], [0]))
        return value

    for kernel in (gram, paths):
        assert np.array_equal(advance(direct, kernel), advance(second, advance(first, kernel)))
    loss = np.max(abs(second @ (first @ latent**2) - second @ (first @ latent)**2))
    assert loss > 0
    print("posterior composition exact, within-copy second-moment loss", loss)


def spatial(m):
    # All four axes are periodic. The zero Fourier mode is omitted.
    s = np.fft.fftfreq(m)
    e = 4*np.sin(np.pi*s)**2
    plane = np.add.outer(e, e)
    den = np.add.outer(plane, plane)
    den.flat[0] = np.inf
    cov = np.abs(np.fft.ifftn(plane[:, :, None, None]/den).real)
    del den
    # Row for the absolute product with the weight on one displacement.
    # Symmetry and max <= tree length <= twice max give comparable rows.
    conv = np.fft.irfftn(np.fft.rfftn(cov)**2, s=cov.shape, axes=(0, 1, 2, 3))
    err = abs(conv.flat[0] - np.sum(cov**2))
    if m == 4:
        direct = np.array([np.sum(cov*np.roll(cov, q, axis=(0, 1, 2, 3)))
                           for q in np.ndindex(cov.shape)])
        err = max(err, np.max(abs(direct - conv.ravel())))
    assert err < 5e-14 and min(conv.ravel()) >= -5e-14
    pair = np.maximum.outer(np.rint(abs(s*m)), np.rint(abs(s*m)))
    radius = 1 + np.maximum.outer(pair, pair)
    row = cov*conv
    w = radius**0.125
    print("side", m, "absolute line, triangle, weighted triangle, fourth weight, error",
          *("%.10g" % z for z in (cov.sum(), row.sum(), (w*row).sum(),
                                   (radius**4*row).sum(), err)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the checks.")
    connected_checks()
    ordered_triangle()
    posterior()
    for side in (4, 8, 12, 16, 24, 32, 48):
        spatial(side)
