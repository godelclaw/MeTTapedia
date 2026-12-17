"""One-loop response of the covariantly transverse period density.

The angular average of the continuum symbol is rational. The second test
uses floating-point Fourier sums for the actual finite lattice, with the
constant block removed. It does not evaluate higher loops or a continuum
limit. Example: python3 averaged_period.py 4 8 16 32
"""

import argparse
from fractions import Fraction
from itertools import combinations, product
from math import factorial, log, pi

import numpy as np


def cross(v):
    x, y, z = v
    return np.array([[0, -z, y], [z, 0, -x], [-y, x, 0]])


def quartic_trace(mats):
    """Fourth coefficient of tr log(I + X t + Y t² + Z t³ + W t⁴)."""
    x, y, z, w = mats
    xx = x @ x
    return (trace(w) - pair(x, z) - pair(y, y)/2
            + pair(xx, y) - pair(xx, xx)/4)


def trace(m):
    return np.trace(m, axis1=-2, axis2=-1)


def pair(u, v):
    return np.einsum('...ij,...ji->...', u, v)


def continuum(weights):
    """Exact spherical averages on S^3. Imaginary factors are explicit."""
    a = [2*i*cross(e) for i, e in zip(weights, np.eye(4, 3, dtype=int))]
    y = -sum(b @ b for b in a)
    # The term linear in the angle is i x with x = -2 sum n_mu a_mu.
    x = [-2*b for b in a]
    e2 = sum(v @ v for v in x) // 4
    e4 = 0
    spin = 0
    ward = 0
    for i, j in product(range(4), repeat=2):
        v, w = x[i], x[j]
        e4 += int(trace(2*v@v@w@w + v@w@v@w))
        b, c = a[i], a[j]
        f = b@c - c@b
        spin += int(trace(f@f))
        e = c@f - f@c
        ward += -int(pair(b, e)) + Fraction(4*int(pair(b, e)), 4)
    assert np.array_equal(e2, -y)
    scalar = (-Fraction(int(pair(y, y)), 2) - int(pair(e2, y))
              - Fraction(e4, 4*24))
    assert scalar == -Fraction(spin, 12) and ward == 0
    return scalar, spin, ward


def multiply(a, b):
    return np.r_[a[0]*b[0]-a[1:]@b[1:],
                 a[0]*b[1:]+b[0]*a[1:]+np.cross(a[1:], b[1:])]


def rotation(q):
    v = cross(q[1:])
    return np.eye(3) + 2*(q[0]*v+v@v)


def stencil(theta, weights):
    """Left-exponential Hessian and gauge columns, grouped by offset."""
    links = [np.r_[np.cos(theta*w), np.sin(theta*w)*v]
             for w, v in zip(weights, np.eye(4, 3))]
    return link_stencil(links)


def link_stencil(links):
    """Saddle matrix for homogeneous links, with the gauge adjoint below."""
    dtype = np.result_type(*links)
    unit = np.eye(4)[0]
    origin = np.zeros(4, dtype=int)
    step = np.eye(4, dtype=int)
    out = {}

    def add(x, i, j, m):
        key = tuple(x)
        if key not in out:
            out[key] = np.zeros((15, 15), dtype=dtype)
        out[key][3*i:3*i+3, 3*j:3*j+3] += m

    for i, q in enumerate(links):
        for x, m in ((origin, -np.eye(3)), (step[i], rotation(q))):
            add(x, i, 4, m)
            add(-x, 4, i, m.T)

    for i, j in combinations(range(4), 2):
        path = ((i, 1, origin), (j, 1, step[i]),
                (i, -1, step[j]), (j, -1, origin))
        prefix = unit
        slots = []
        for a, sign, x in path:
            q = links[a]
            if sign < 0:
                prefix = multiply(prefix, q*np.array([1, -1, -1, -1]))
            slots.append((a, x, sign*rotation(prefix)))
            if sign > 0:
                prefix = multiply(prefix, q)
        # One ordered commutator for an unordered pair of distinct slots.
        for r, (a, x, v) in enumerate(slots):
            for s, (b, y, w) in enumerate(slots):
                block = prefix[0]*np.eye(3) + np.sign(r-s)*cross(prefix[1:])
                add(y-x, a, b, v.T@block@w)
    return out


def lattice_jet(weights):
    """Sample a trigonometric polynomial, round integer derivatives."""
    grid = 64
    samples = [stencil(2*pi*i/grid, weights) for i in range(grid)]
    offsets = list(samples[0])
    data = np.array([[s[x] for x in offsets] for s in samples])
    coef = np.fft.fft(data, axis=0)/grid
    omega = np.fft.fftfreq(grid, 1/grid)
    assert abs(coef[abs(omega) > 24]).max() < 1e-12
    jet = []
    for j in range(5):
        d = np.einsum('k,krij->rij', (1j*omega)**j, coef)
        assert abs(d-d.real.round()).max() < 1e-6
        jet.append(d.real.round()/factorial(j))
    return np.array(offsets), np.array(jet).transpose(1, 0, 2, 3).reshape(len(offsets), -1)


def lattice(p, packed):
    offsets, jet = packed
    blocks = (np.exp(1j*p@offsets.T) @ jet).reshape(-1, 5, 15, 15)
    assert abs(blocks-blocks.conj().swapaxes(-1, -2)).max() < 1e-10
    d = blocks[:, :, :12, 12:]
    dual = d.conj().swapaxes(-1, -2)
    ghost = np.stack([sum(dual[:, k] @ d[:, j-k] for k in range(j+1))
                      for j in range(5)], axis=1)
    lam = (4*np.sin(p/2)**2).sum(axis=1)
    assert abs(ghost[:, 0] - lam[:, None, None]*np.eye(3)).max() < 1e-10
    h0 = blocks[:, 0, :12, :12] + d[:, 0] @ dual[:, 0]
    assert abs(h0-lam[:, None, None]*np.eye(12)).max() < 1e-10

    def term(xx):
        b = np.linalg.inv(xx[:, 0])
        return quartic_trace([b @ xx[:, j] for j in range(1, 5)])

    out = term(blocks)/2 - term(ghost)
    assert abs(out.imag).max() < 1e-8 * max(1, abs(out.real).max())
    return out.real


def flat(p, axis):
    # Horizontal determinant on a commuting tuple. The charged modes
    # have scalar symbols shifted by ±2 theta.
    c, s = np.cos(p[:, axis]), np.sin(p[:, axis])
    inv = 1/(4*np.sin(p/2)**2).sum(axis=1)
    x, y, z, w = 4*s*inv, 4*c*inv, -8*s*inv/3, -4*c*inv/3
    return 2*(w-x*z-y*y/2+x*x*y-x**4/4)


def sum_grid(n, packed):
    # Reflections and the separate exchanges of the active and inactive
    # axes leave the mixed coefficient invariant.
    pairs = [(a, b, (1 if a == b else 2)*(1 if 2*a in (0, n) else 2)
              *(1 if 2*b in (0, n) else 2))
             for a in range(n//2+1) for b in range(a+1)]
    sites = np.array([(a, b, c, d, x*y)
                      for (a, b, x), (c, d, y) in product(pairs, repeat=2)
                      if a+c > 0])
    assert sites[:, 4].sum() == n**4 - 1
    total = 0
    for i in range(0, len(sites), 512):
        seg = sites[i:i+512]
        p = seg[:, :4]*(2*pi/n)
        total += (lattice(p, packed) - flat(p, 0) - flat(p, 1))@seg[:, 4]
    return total/(2*n**4)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sides", nargs="*", type=int, default=[4, 8, 16, 32])
    args = parser.parse_args()
    ab = [1, 1, 0, 0]
    one = [1, 0, 0, 0]
    assert sum(continuum(one)) == 0
    print("scalar, spin, longitudinal", continuum(ab))
    ratio = sum(continuum(ab))/16
    assert ratio == -Fraction(11, 3)
    print("coefficient of log(side) × pi²", ratio)
    print("doubling", float(ratio)*log(2)/pi**2)
    rng = np.random.default_rng(42)
    p = rng.uniform(-pi, pi, (100, 4))
    err = max(abs(lattice(p, lattice_jet(one))-flat(p, 0)))
    print("flat cross-check", err)
    assert err < 1e-10
    data = lattice_jet(ab)
    assert max(abs(lattice(p, data)-lattice(-p[:, [1, 0, 3, 2]], data))) < 1e-10
    print("side, coefficient, difference from half side, finite part")
    values = {}
    for side in args.sides:
        val = sum_grid(side, data)
        values[side] = val
        print(side, val, val-values.get(side//2, np.nan),
              val-float(ratio)*log(side)/pi**2, flush=True)
