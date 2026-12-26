"""Centered SU(2) path variance on a flux background with nested sine modes.

The first calculation uses the exact Abelian subsector of the four-dimensional
kernel at finite period. The radii are evaluated by path sums and the log
normalizers by positive one-dimensional quadrature. The second calculation
uses the coefficient in the limit of large final period at fixed depth.
Numbers printed here are floating-point diagnostics.
"""

from math import pi, sqrt

import numpy as np
from scipy.special import ive


AMPLITUDE = 0.2


def offsets(a):
    assert a >= 3 and a % 2 == 1
    k = a // 2
    return np.arange(-k, k + 1)


def kinetic(s):
    return s * (1.0 - ive(2, s) / ive(1, s))


def radial(s, w, order):
    """K(s)-K(s sqrt(1-w)), stable when w is much smaller than eps."""
    nodes, weights = np.polynomial.legendre.leggauss(order)
    small = w / (1 + np.sqrt(1 - w))
    return 0.5 * small * sum(
        weight * kinetic(s * r) / r
        for node, weight in zip(nodes, weights)
        for r in [1 - 0.5 * (1 - node) * small]
    )


def finite(a, m, side, s, sign, order=6):
    """Exact polar update modulo the flux seam, with period a**m in the perturbation."""
    z = offsets(a)
    sig = np.mean(z * z)
    x = np.arange(a**m)
    u = sum(a**d * np.sin(2 * pi * x / a**d) for d in range(1, m + 1))
    u *= AMPLITUDE * sign / sqrt(m)
    costs = []
    actions = []
    remaining = []
    for j in range(m + 1):
        length = side * a ** (m - j)
        phi = 2 * pi / length**2
        dv = phi * (1 + np.roll(u, -1) - u)
        actions.append(length**4 * 8 * np.mean(np.sin(0.5 * dv) ** 2))
        if j == m:
            break

        def measure(w, linear):
            assert min(w) >= 0 and max(w) < 0.75
            costs.append(float((length // a) ** 4 * np.mean(radial(s, w, order))))
            # Projection just on the transverse coordinate. The extra class
            # indicators can only decrease this residual.
            remaining.append(float((length // a) ** 4 * np.mean(w - linear)))

        c = np.arange(0, len(u), a)
        ix = (c[:, None] + z) % len(u)
        # Direction two, with the common phase a*phi*(ax+u(ax)) factored out.
        arg = a * phi * (z + u[ix] - u[c, None])
        real = -2 * np.sin(0.5 * arg) ** 2
        imag = np.sin(arg)
        loss = -real.mean(axis=1)
        sine = imag.mean(axis=1)
        measure(2 * loss - loss**2 - sine**2,
                ((real * z).mean(axis=1)**2 + (imag * z).mean(axis=1)**2) / sig)
        future = u[c] / a + np.arctan2(sine, 1 - loss) / (a * a * phi)

        # Direction one. The two possible relative connector orders have equal
        # multiplicity. Averaging over the second offset makes the mean real.
        v = phi * (a + np.roll(u, -a) - u)
        v = np.concatenate((v[ix], np.repeat(v[c, None], a, axis=1)), axis=1)
        loss = sum(np.mean(2 * np.sin(0.5 * t * v) ** 2, axis=1) for t in z) / a
        first = sum(np.mean(t * np.sin(t * v), axis=1) for t in z) / a
        measure(2 * loss - loss**2, first**2 / sig)
        u = future
    return np.array(actions), sum(costs) - 0.5 * kinetic(s) * sig / a**2 * sum(actions[1:]), sum(remaining)


def limit(a, m, s):
    """Large-period error split into sign-odd and sign-even parts."""
    z = offsets(a)
    sig = np.mean(z * z)
    wave = np.mean(z * np.sin(2 * pi * z / a))
    odd = even = 0.0
    for j in range(m):
        d = np.arange(1, m - j + 1)
        inv = np.power(1.0 / a, d)
        b = np.sinc(inv) / np.sinc(inv * (1.0 / a)**j)
        odd += 2 * a**3 * b[0] * wave / sqrt(m)
        # Write (1-c**2)/inv**2 with a half angle to avoid cancellation.
        half = np.pi * inv[:, None] * z
        t = 2 * np.mean((np.pi * z * np.sinc(half / pi)) ** 2, axis=1)
        c = 1 - inv**2 * t
        g = np.pi * a * np.sinc(a * inv)
        even += np.sum(b**2 * (0.5 * a**2 * t * (1 + c)
                               + 2 * sig * (1 - 2 * c**2) * g**2)) / m
    return kinetic(s) * (2 * pi)**2 / (2 * a**4) * np.array([AMPLITUDE * odd, AMPLITUDE**2 * even])


def compare(a, m, side, s):
    f1, e1, r1 = finite(a, m, side, s, 1)
    f2, e2, r2 = finite(a, m, side, s, -1)
    check = max(abs(e - finite(a, m, side, s, sign, 10)[1])
                for e, sign in ((e1, 1), (e2, -1)))
    error = np.array([0.5 * (e1 - e2), 0.5 * (e1 + e2)])
    delta = max(abs(error - limit(a, m, s)))
    print(f"{a:2} {m:3} {side:4} {e1:12.5f} {e2:12.5f} {max(abs(f1-f2)):9.2e} "
          f"{delta:9.2e} {check:9.2e} {max(r1,r2):11.5f}")
    assert e1 > 0 > e2 and 0 <= min(r1, r2) <= max(r1, r2) < 0.4
    assert check < 1e-10 and delta < 25 / side**4


if __name__ == "__main__":
    precision = 16.0
    print("precision", precision, "amplitude", AMPLITUDE)
    print(" a   m side        plus        minus   actions     limit   Gauss      omitted")
    for a0, m0 in ((3, 5), (3, 10), (5, 6)):
        for length0 in (8, 32, 128):
            compare(a0, m0, length0, precision)
    print(" a   m    odd/sqrt(m)       even    predicted limit")
    for a0 in (3, 5):
        z0 = offsets(a0)
        ref = (AMPLITUDE * kinetic(precision) * (2*pi)**2 / a0 * np.sinc(1/a0)
               * np.mean(z0 * np.sin(2*pi*z0/a0)))
        assert abs(ref - 2*pi*AMPLITUDE*kinetic(precision)) < 1e-12
        for m0 in (1, 4, 16, 64, 256):
            pos, neg = limit(a0, m0, precision)
            print(f"{a0:2} {m0:3} {pos/sqrt(m0):14.7f} {neg:10.6f} {ref:18.7f}")
