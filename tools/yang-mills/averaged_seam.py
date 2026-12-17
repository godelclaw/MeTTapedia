"""Period curvature in the conditional Wilson response.

Run python3 averaged_seam.py beside averaged_two_pin.py. The kernel
normalization is computed with rational arithmetic. The Fourier and
heat comparisons concern one Gaussian insertion, with the factor
-L^(-3) removed, and use floating point throughout.
"""

from fractions import Fraction as Q
from math import pi, prod

import numpy as np

from averaged_two_pin import phase_grid


def radial_log():
    """Reference Gaussian covariance I/4 in three dimensions."""
    def moment(j):
        return Q(prod(range(3, 2*j+2, 2)), 4**j)

    h1 = {2: Q(1, 6), 1: -Q(1, 3)}
    h2 = {3: -Q(1, 180), 2: -Q(1, 90)}
    a = sum(c*moment(i) for i, c in h1.items())
    b = sum(c*moment(i) for i, c in h2.items())
    second = sum(c*d*moment(i+j) for i, c in h1.items() for j, d in h1.items())
    print("log normalizer", a, b+(second-a*a)/2)
    assert a == -Q(3, 32)
    assert b+(second-a*a)/2 == -Q(3, 256)


def direct(side, n, sites):
    """Three-dimensional transform on the k0 = 0 slice, zero label removed."""
    t, b = phase_grid(side, n)
    denom = t[:, None, None] + t[None, :, None] + t[None, None, :]
    denom[0, 0, 0] = np.inf
    num = (t*b**2)[:, None, None] * np.outer(b, b)
    grid = np.fft.ifftn(n**4*num/denom**2)
    return grid[tuple(n*sites.T)]


def heat(side, n, sites, step):
    """Integral of t exp(-t Delta) in log time, separating the three axes."""
    t, b = phase_grid(side, n)
    time = np.exp(np.arange(-28, 2*np.log(side)+4, step))
    lap = np.exp(-np.outer(time, t))/side
    modes = np.outer(np.fft.fftfreq(side), 2*pi*n*np.unique(sites))
    wave = np.cos(modes)
    i, j, k = np.searchsorted(np.unique(sites), sites).T
    one = lap @ ((t*b*b)[:, None]*wave)
    other = lap @ (b[:, None]*wave)
    return (step*n**4*time**2) @ (one[:, i]*other[:, j]*other[:, k])


def projection():
    sites = np.array([[0, 0, 0], [1, 3, 1], [4, 0, 0], [0, 7, 0], [2, 2, 2]])
    for side in (32, 64):
        err = max(abs(direct(side, 4, sites)-heat(side, 4, sites, .08)))
        print("side", side, "direct versus heat", err)
        assert err < 2e-13
    n = 4
    offsets = np.array([4, 8, 16, 32])
    axis = np.eye(3, dtype=int)
    sites = np.vstack([np.outer(offsets, d) for d in (axis[1], axis[0])])
    sites = np.vstack([sites, [[1, 16, 1], [2, 32, 2]]])
    r = np.linalg.norm(sites, axis=1)
    target = (1-(sites[:, 0]/r)**2)/(8*pi)
    for side in (1024, 4096, 16384):
        a, b = (r*heat(side, n, sites, step)/n**3 for step in (.16, .08))
        print("side", side, "scaled values", b, "refinement", max(abs(a-b)))
        assert max(abs(a-b)) < 2e-9
        assert min(b[target > .03]) > 0
    print("infinite volume leading term", target)
    assert max(abs(b[r >= 16]-target[r >= 16])) < .001


if __name__ == "__main__":
    radial_log()
    projection()
