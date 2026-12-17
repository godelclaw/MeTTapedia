"""Cross-check the flat rooted Hessian against the solved low Fourier mode.

The direct calculation uses free tree coordinates for the whole history.
The alias calculation only constructs the outgoing four-dimensional
quadratic correction. Includes the zero mode and all volume factors,
for a single real color. Floating-point diagnostic.

Example: python3 averaged_cell_determinant.py 1 2
"""
import argparse
from itertools import combinations, product
from math import log, pi

import numpy as np

from averaged_wilson_logdet_response import History, Stencil


def aliases(p, n):
    z = np.array(list(product(range(n), repeat=4)))
    k = (p+2*pi*z)/n
    # Geometric series on the cell, continuous at frequency zero.
    c = np.exp(.5j*(n-1)*k)*np.sinc(.5*n*k/pi)/np.sinc(.5*k/pi)
    b = c*c.prod(axis=1, keepdims=True)/n
    return k, c, b


def low_solve(p, j):
    n = 2**j
    k, c, b = aliases(p, n)
    delta = (abs(np.expm1(1j*k))**2).sum(axis=1)
    # Anchor restriction replaces the site average in the gradient direction.
    a = b[0].prod()/c[0].prod()
    # Longitudinal inputs are annihilated by curl B^{-1} Q.
    cov = (abs(b[1:])**2/delta[1:, None]).sum(axis=0)
    for h in range(j):
        tail = aliases(p, 2**h)[2]
        cov += .25*(abs(tail)**2).sum(axis=0)
    d = np.expm1(1j*k[0])
    curl = np.array([d[i]*np.eye(4)[l]-d[l]*np.eye(4)[i]
                     for i, l in combinations(range(4), 2)])
    moment = cov/abs(b[0])**2
    correction = np.eye(6)+(curl*moment)@curl.conj().T
    noise_slots = 4*(n**4-1)//15
    volume = 4*log(n)+2*noise_slots*log(2)
    return (volume + 2*np.log(delta[1:]).sum()+2*log(abs(a)) +
            np.linalg.slogdet(correction)[1])


def test(j):
    h = History(j)
    flat = Stencil(len(h.indices), h.flat_entries())
    rng = np.random.default_rng(413)
    momenta = [np.zeros(4), pi*np.ones(4), np.array([pi, 0, 0, -pi]),
               1e-6*np.ones(4), *rng.uniform(-pi, pi, (8, 4))]
    worst = 0.
    for p in momenta:
        matrix = flat.at(p, p, 0)[0][4:, 4:]
        ld = 2*logdiag(np.linalg.cholesky(matrix))
        worst = max(worst, abs(ld-low_solve(p, j)))
    print("depth", j, "free links", len(h.indices)-4, "max error", worst)
    assert worst < 2e-10


def logdiag(a):
    return float(np.log(np.diag(a).real).sum())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("depth", type=int, nargs="*", default=[1, 2])
    args = parser.parse_args()
    for depth in args.depth:
        test(depth)
