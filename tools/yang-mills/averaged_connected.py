"""Finite certificates for the connected Wilson comparison in Appendix M.

The FFT proposes a dyadic test vector. Only the integer residual and
the local stencil checks certify the inequalities. There is no assumption
on the accuracy of the solver. The one-dimensional integral bounds and
the scalar power-series estimates use rational endpoints. Run with
--output averaged_connected_results.json to also save the check record.
"""

import argparse
import json
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt, prod
from pathlib import Path

import numpy as np
from scipy.fft import fftn, ifftn

if not __debug__:
    raise RuntimeError("Enable assertions to run the certificates.")

planes = list(combinations(range(4), 2))


def grad(a, i):
    return np.roll(a, -1, i) - a


def curl(a):
    return np.stack([grad(a[k], i) - grad(a[i], k) for i, k in planes])


def lap(a):
    return sum(2 * a - np.roll(a, 1, i) - np.roll(a, -1, i) for i in range(1, 5))


def cod(a):
    return sum(np.roll(a[i], 1, i) - a[i] for i in range(4))


def dc(a):
    c = cod(a)
    z = lap(a)
    for i in range(4):
        z[i] -= grad(c, i)
    return z


def block16(a):
    b = np.stack([x + np.roll(x, -1, i) for i, x in enumerate(a)])
    for i in range(1, 5):
        b += np.roll(b, -1, i)
    return b[:, ::2, ::2, ::2, ::2].copy()


def trans16(a):
    b = np.zeros((4,) + tuple(2 * n for n in a.shape[1:]), dtype=a.dtype)
    b[:, ::2, ::2, ::2, ::2] = a
    for i in range(1, 5):
        b += np.roll(b, 1, i)
    for i in range(4):
        b[i] += np.roll(b[i], 1, i)
    return b


def even(e):
    return tuple(slice(x, None, 2) for x in e)


def paths(a):
    s = np.zeros_like(a[0])
    for e in product(range(2), repeat=4):
        if not any(e):
            continue
        i = max(i for i in range(4) if e[i])
        src = even(tuple(0 if k == i else x for k, x in enumerate(e)))
        s[even(e)] = s[src] + a[i][src]
    return s


def treemask(a):
    for e in product(range(2), repeat=4):
        if not any(e):
            continue
        i = max(i for i in range(4) if e[i])
        a[i][even(tuple(0 if k == i else x for k, x in enumerate(e)))] = 0


def fix(a, r):
    p = paths(a)
    z = sum(p[even(e)] for e in product(range(2), repeat=4)) / 16 - r
    for e in product(range(2), repeat=4):
        u = p[even(e)]
        u[:] = z - u
    return np.stack([a[i] + grad(p, i) for i in range(4)]), p


def propose(n):
    s = (n,) * 4
    p = np.indices(s) * 2 * np.pi / n
    d = np.expm1(1j * p)
    u = np.arange(n * 4, dtype=float) * np.pi / (n * 2)
    lapl = sum(
        (4 * np.sin(u / 2) ** 2).reshape((1,) * i + (-1,) + (1,) * (3 - i))
        for i in range(4)
    )
    lapl.flat[0] = 1.0

    def propagate(a):
        rhs = trans16(trans16(a)) / 256
        for i in range(4):
            rhs[i] = ifftn(fftn(rhs[i]) / lapl).real
        return rhs

    # Diagonal propagator of doubly averaged Feynman links by impulse.
    e = np.zeros((4,) + s)
    e[(0,) * 5] = 1.0
    w = np.stack([e[0]] * 4)
    v = block16(block16(propagate(w))) / 256 + block16(trans16(w)) / 1024 + w / 4
    wh = np.stack([1 / fftn(x).real for x in v])
    den = (abs(d) ** 2 * wh).sum(axis=0)
    den.flat[0] = 1
    phi = -wh[0] * d[0].conj() / den
    lam = wh * (1.0 * (np.arange(4) == 0)[:, None, None, None, None] + d * phi)
    lam[:, 0, 0, 0, 0] = 0
    dual = np.stack([ifftn(x).real for x in lam])
    a = propagate(dual)
    a[0] += 1 / (4 * n**4)
    b = block16(a) / 16 + trans16(dual) / 64
    bt, pb = fix(b, ifftn(phi).real)
    at, _ = fix(a, -pb)
    return at, bt, e


def check(a, b, e):
    w = b * 16 - block16(a)
    t = e * 16 - block16(b)
    r = dc(a) * 64 - trans16(w)
    s = w * 16 - trans16(t)
    treemask(r)
    treemask(s)
    return r, s


def fold(x, h):
    """Periodize a middle 2-form onto the box with retained side h."""
    for j in range(1, 5):
        k = x.swapaxes(1, j)
        y = np.zeros((k.shape[0], h * 2, *k.shape[2:]), dtype=k.dtype)
        for i in range(k.shape[1]):
            y[:, i % (2 * h)] += k[:, i]
        x = y.swapaxes(1, j)
    return x


def maxabs(x):
    return max(int(x.max()), -int(x.min()))


def squares(x):
    """Exact sum via 22-bit limbs. The partial sums fit in int64."""
    assert x.dtype == np.int64 and maxabs(x) < 2**44
    total = 0
    flat = x.ravel()
    for i in range(0, len(flat), 2**16):
        v = flat[i : i + 2**16]
        a, b = np.divmod(v, 2**22)
        total += (int(a @ a) << 44) + (int(a @ b) << 23) + int(b @ b)
    return total


def integer_trial():
    n, c = 15, 2**40
    a, b, _ = propose(n)

    def extend(x):
        assert np.isfinite(x).all() and np.max(np.abs(x)) < 1
        k = x.shape[1] // n
        y = np.zeros((4,) + ((n + 2) * k,) * 4, dtype=np.int64)
        z = y[:, k:-k, k:-k, k:-k, k:-k]
        z[:] = np.rint(c * x).astype(np.int64)
        for j in range(1, 5):
            z[:] = np.roll(z, n // 2 * k, j)
        treemask(y)
        assert maxabs(y) <= c
        return y

    a = extend(a)
    b = extend(b)
    e = np.zeros((4,) + (17,) * 4, dtype=np.int64)
    e[(0, 8, 8, 8, 8)] = c
    # Inputs <=2^40. Row sums of d*d, 16 S, 16 S* are <=32,32,2.
    # The free Euler residuals below include the integer multiplier 64.
    r, s = check(a, b, e)
    del a
    r2, s2 = squares(r), squares(s)
    assert Q(r2, (64 * c) ** 2) < Q(63, 10**8) ** 2
    assert Q(s2, (64 * c) ** 2) < Q(2, 10**8) ** 2
    del r, s
    d = curl(b)
    folded = []
    for h in range(3, 18):
        u = fold(d, h)
        m, y = maxabs(u), squares(u)
        assert Q(m, c) < Q(153, 1000)
        assert Q(y, c**2) < Q(952, 1000) ** 2
        folded.append({"h": h, "max_numerator": m, "squares_numerator": y})
    return {
        "scale": c,
        "residual_scale": 64 * c,
        "fine_residual_squares": r2,
        "middle_residual_squares": s2,
        "wrap": folded,
    }


def ct(a):
    """Transpose of the oriented curl."""
    b = np.zeros((4,) + a[0].shape, dtype=a.dtype)
    for x, (i, k) in zip(a, planes):
        b[k] += np.roll(x, 1, i) - x
        b[i] -= np.roll(x, 1, k) - x
    return b


def flux16t(e):
    """Transpose of the sum of sixteen translated 2 by 2 fluxes."""
    a = np.zeros((6,) + tuple(2 * i for i in e.shape[1:]), dtype=e.dtype)
    a[:, ::2, ::2, ::2, ::2] = e
    for i in range(1, 5):
        a += np.roll(a, 1, i)
    for x, (i, k) in zip(a, planes):
        x += np.roll(x, 1, i)
        x += np.roll(x, 1, k)
    return a


def stencil():
    # A centered column suffices by permutations and translations.
    e = np.zeros((6,) + (8,) * 4, dtype=np.int64)
    p = (0, 4, 4, 4, 4)
    e[p] = 1
    d = ct(e)
    u = flux16t(e)
    f = trans16(d)
    assert np.array_equal(f, ct(u))
    # The identity minus the coexact Laplacian /16, four times.
    # Its integer numerator has row sum <=56 before cancellation.
    assert maxabs(u) <= 4
    v = u
    for _ in range(4):
        v = 16 * v - lap(v) + curl(ct(v))
    cap = Q(int(np.sum(u * v)), 16**6)
    assert cap < Q(38, 100)
    # A=f/64, B=trial/1024. The gain beyond dd*/4 is R/4096.
    trial = block16(f) + 256 * d
    R = curl(block16(8 * f - lap(f)))
    diag = Q(int(R[p]), 4096)
    R[p] = 0
    cross = Q(maxabs(R), 4096)
    noise = max(
        Q(4 * squares(block16(np.roll(trial, shift, axis=(1, 2, 3, 4)))), 16384**2)
        for shift in product(range(2), repeat=4)
    )
    assert diag - noise > Q(15, 100)
    assert cross < Q(4, 100) and noise < Q(24, 1000)
    assert (Q(1, 4) + cross + noise + cap - (diag - noise)) / Q(115, 100) < Q(48, 100)
    return {
        "upper_extra": str(cap),
        "diagonal_credit": str(diag),
        "off_diagonal": str(cross),
        "outgoing_cost": str(noise),
    }


SCALE = 2**160


def eneg(x, upper):
    """Dyadic enclosure of exp(-x) by repeated directed squaring."""
    if x < 0:
        return 1 / eneg(-x, not upper)
    n = 2**32
    assert x < n
    q = n / (n + x) if upper else 1 - x / n
    a = q.numerator * SCALE // q.denominator + int(upper)
    for _ in range(32):
        a = (a * a + int(upper) * (SCALE - 1)) // SCALE
    return Q(a, SCALE)


def moments():
    m = 1024
    s = Q(35, 100)

    def h(x):
        return x**7 / (1 + x**6)

    def table(lo, hi):
        lower = Q(0)
        uppers = [Q(0)] * 6
        for i in range(6 * m):
            l, u = Q(i, m), Q(i + 1, m)
            x, y = lo * l * l / 2, hi * u * u / 2
            z = eneg(u * u / 2 + Q(337, 100) * h(y) + (1 + y) / 1000, False)
            w = eneg(l * l / 2 + 3 * h(x) - Q(1, 1000), True)
            lower += l * l * z / m
            for j in range(6):
                uppers[j] += u ** (2 * j + 4) * w / m
        ratios = [
            (v + Q(1, 10**18)) / (lower * s**k * prod(range(1, 2 * k + 2, 2)))
            for k, v in enumerate(uppers, 1)
        ]
        assert max(ratios) < 1
        return [(r.numerator * 10000 // r.denominator + 1) for r in ratios]

    assert eneg(Q(69), True) * 6**14 / 21 < Q(1, 10**18)
    assert 22 < (s * (1 + 3 * Q(115, 100))) ** 7
    return [table(Q(i, 100), Q(j, 100)) for i, j in [(115, 127), (127, 138)]]


def pow_upper(x):
    """Rational upper bound for x^(-3/2)."""
    n = isqrt((x.numerator * SCALE * SCALE) // x.denominator)
    return SCALE / (n * x)


def wick():
    s = Q(35, 100)
    M = Q(52, 1000)

    def ulog(r):
        b = s * r / (1 - r * r)
        G = pow_upper((1 - r * b) ** 2 - b * b)
        u = s / ((1 - r) * (1 - r - s * r))
        a = G * eneg(-2 * u * M, True) / 2
        assert 0 < a < 1
        return (
            u
            * u
            * (
                3 * a / (1 - a) ** 2
                + 24 * u * M * a * (1 + a) / (1 - a) ** 3
                + 16 * u * u * M * M * a * (1 + 4 * a + a * a) / (1 - a) ** 4
            )
        )

    def first():
        a = eneg(-2 * s * M, True) / 2

        def L(i, p):
            return a * p / (1 - a) ** i

        d2 = L(2, 1)
        d3 = L(3, 1 + a)
        d4 = L(4, 1 + 4 * a + a * a)
        d5 = L(5, 1 + 11 * a + 11 * a * a + a**3)
        return (4 * s + 2 * s * s) * (
            6 * s * d2
            + 78 * M * s * s * d3
            + 112 * M * M * s**3 * d4
            + 32 * M**3 * s**4 * d5
        )

    def real(r):
        c = r / (1 - r * r)
        b = s * c
        u = s / ((1 - r) ** 2 * (1 - b))
        return (
            2
            * eneg(-3 * r * b - 2 * u * M, True)
            * pow_upper(1 - b * b)
            * u
            * u
            * (3 + 24 * u * M + 16 * u * u * M * M)
        )

    r0 = Q(1, 5)
    r1 = Q(48, 100)
    bounds = [
        first(),
        ulog(r0) / r0**2,
        (real(Q(0)) + real(r0)) / r0**2,
        (real(Q(0)) + real(r1)) / r1**2,
    ]
    assert bounds[0] < 16 and max(bounds[1:]) < 240
    return [x.numerator * 100 // x.denominator + 1 for x in bounds]


def harmonic():
    from math import comb, factorial

    def moment(n):
        return Q(2**n * factorial(n), (n + 1) * prod(range(1, 2 * n + 2, 2)))

    k = [Q(0)]
    for n in range(1, 6):
        k.append(
            moment(n)
            - sum(comb(n - 1, j - 1) * k[j] * moment(n - j) for j in range(1, n))
        )
    assert k[5] == -Q(104, 31185)
    heat = [Q(1, 32)]
    for i in range(1, 6):
        n = 12 - 2 * i
        heat.append(heat[-1] * n * (n + 1) / (2 * i))
    return {
        "cumulants": [str(t) for t in k[1:]],
        "heat_coefficients": [str(t) for t in heat],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    opt = parser.parse_args()
    result = {
        "stencil": stencil(),
        "moment_ratio_caps_in_ten_thousandths": moments(),
        "wick_caps_in_hundredths": wick(),
        "harmonic": harmonic(),
        "integer_trial": integer_trial(),
    }
    text = json.dumps(result, indent=2) + "\n"
    if opt.output:
        opt.output.write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
