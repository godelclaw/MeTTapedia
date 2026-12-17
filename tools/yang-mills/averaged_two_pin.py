"""Two plaquettes in the averaged Wilson history, Appendix S.

Run python3 averaged_two_pin.py alongside averaged_physical.py.
The angular moments and Taylor coefficients use exact fractions. The
heat integrals check the periodic Maxwell covariance numerically. They
are not a simulation of the interacting Wilson law.
"""

from fractions import Fraction as Q
from itertools import combinations
from math import factorial, pi

import numpy as np

from averaged_physical import log_coefficients

if not __debug__:
    raise RuntimeError("Enable assertions for the comparisons.")


def periods():
    # A row gives the coefficients of v_i in v_a e_b - v_b e_a.
    axes = list(combinations(range(4), 2))
    basis = np.eye(4, dtype=int)
    rows = [np.outer(basis[a], basis[b]) - np.outer(basis[b], basis[a])
            for a, b in axes]

    def product(a, b):
        # E[(v' a v)(v' b v)] for v uniform on S^3.
        return Q(int(a.trace() * b.trace() + (a @ b).trace()
                     + (a @ b.T).trace()), 24)

    mat = []
    for i, a in enumerate(rows):
        line = []
        for j, b in enumerate(rows):
            u, v, w = a @ a.T, b @ b.T, a @ b.T
            assert Q(int(w.trace()), 2) == (i == j)
            value = product(w, w) + product(u, v) - Q(1, 4)
            assert value == [Q(-1, 12), Q(1, 24), Q(5, 12)][
                len(set(axes[i]) & set(axes[j]))]
            line.append(value)
        mat.append(line)
    print("period row", axes, *(str(x) for x in mat[0]))
    assert sum(map(sum, mat)) == 3  # Var(chi-square(6) / 2)
    # Check all eigenvalues without a floating-point diagonalization.
    k = np.array(mat, dtype=object)
    one = np.eye(6, dtype=int)
    assert not np.any((k - one*Q(1, 2)) @ (k - one*Q(1, 4)))
    series = log_coefficients([Q(1, factorial(2*i+1)) for i in range(5)])
    assert series[1:4] == [Q(1, 6), Q(-1, 180), Q(1, 2835)]
    print("log(sinh z/z), even coefficients", *map(str, series[1:4]))


def ordered_cuts():
    """Exact matrix series for a chain of separating lines, with two colors.

    For a product of ordered insertions a cut can be placed in any gap,
    including both exterior gaps. Check that summing over nonempty cut sets
    gives the original matrix product, and that stopping after a single
    cut overcounts. This is a finite combinatorial test.
    """
    left, right = np.array([2, -1]), np.array([1, 3])
    letters = [np.array([[2, 1], [1, 0]]), np.array([[0, -1], [-1, 1]])]
    eye = np.eye(2, dtype=int)
    assert not np.array_equal(letters[0] @ letters[1], letters[1] @ letters[0])
    count = 0
    for degree in range(7):
        for word in range(1 << degree):
            chain = [letters[(word >> i) & 1] for i in range(degree)]
            pieces = {}
            for start in range(degree+1):
                part = eye
                pieces[start, start] = part
                for stop in range(start+1, degree+1):
                    part = part @ chain[stop-1]
                    pieces[start, stop] = part
            target = left @ pieces[0, degree] @ right
            total = 0
            for m in range(1, degree+2):
                terms = 0
                for cuts in combinations(range(degree+1), m):
                    value = left
                    for i, j in zip((0,)+cuts, cuts+(degree,)):
                        value = value @ pieces[i, j]
                    terms += value @ right
                if m == 1:
                    assert terms == (degree+1)*target
                total += (-1)**(m-1)*terms
            assert total == target
            count += 1
    print("ordered chains", count)


def phase_grid(side, n):
    k = np.fft.fftfreq(side)
    return 4*np.sin(np.pi*k)**2, (np.sinc(k*n)/np.sinc(k))**2


def direct(side, n, offsets):
    """Four-dimensional sum, for comparison at small side."""
    t, b = phase_grid(side, n)
    denom = sum(t.reshape((1,)*i + (-1,) + (1,)*(3-i)) for i in range(4))
    denom[0, 0, 0, 0] = np.inf
    val = ((t[:, None]+t[None, :]) * np.outer(b*b, b*b))[:, :, None, None]
    a = (val * np.outer(b, b) / denom).mean(axis=(0, 1, 3))
    return np.fft.ifft(a).real[n*offsets] * n**4


def heat(side, n, offsets, step):
    """Two parallel 01 faces displaced along axis 2, no shared noise."""
    t, b = phase_grid(side, n)
    # Parameter u = log time in the heat integral of 1 / sum t_i.
    u = np.arange(-36, 2*np.log(side)+4, step)
    time = np.exp(u)
    lap = np.exp(-np.outer(time, t))/side
    w = 2*step*n**4*time*(lap @ (t*b*b))*(lap @ (b*b))*(lap @ b)
    return np.fft.ifft((w @ lap)*b).real[n*offsets]*side


def spatial():
    offsets = np.array([3, 4, 5, 6])
    err = np.max(abs(direct(24, 2, offsets)-heat(24, 2, offsets, 0.1)))
    assert err < 2e-15
    print("direct versus heat, max absolute error", err)
    offsets = np.array([4, 8, 16, 32, 64])
    for n in (4, 8, 16):
        for m in (256, 512):
            side = m*n
            a = heat(side, n, offsets, 0.16)*offsets**4
            b = heat(side, n, offsets, 0.08)*offsets**4
            err = np.max(abs(a-b))
            print("N, M", n, m, "distance^4 c", b, "refinement", err)
            assert err < 1e-7
            assert max(abs(b[2:4] - 1/pi**2)) < 0.002
    print("transverse limits", 1/pi**2, 1.5/pi**4)


if __name__ == "__main__":
    periods()
    ordered_cuts()
    spatial()
