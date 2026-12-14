"""Bulk tests for the normalized averaged SU(2) kernel.

Run python3 averaged_bulk.py --output averaged_bulk_results.json.
Requires NumPy, SciPy and autograd. The compact Poisson trial, scalar
series and strip tests use exact residuals or rational arithmetic.
The periodic stationary series and open-box optimizations are diagnostics.
"""

import argparse
import json
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial, prod
from pathlib import Path

import autograd.numpy as an
import numpy as np
from autograd import value_and_grad
from averaged_connected import squares
from scipy.fft import fftn, ifftn
from scipy.optimize import minimize

pairs = list(combinations(range(4), 2))


def data(L, plane=(0, 1)):
    """Raw strips, centered strips and translated flux, in plane order."""
    a1, a2 = plane
    n = 6 * L**4
    D = np.zeros((4, 16, n))
    F = np.zeros(n)
    P = np.eye(4, dtype=int)
    for i, (a, mu, s) in enumerate(
        [
            (0 * P[a1], a1, 1),
            (2 * P[a1], a2, 1),
            (2 * P[a2], a1, -1),
            (0 * P[a1], a2, -1),
        ]
    ):
        for j, eps in enumerate(product([0, 1], repeat=4)):
            x = a.copy()
            for k, b in enumerate(eps):
                if b:
                    if k != mu:
                        p = pairs.index(tuple(sorted((k, mu))))
                        for t in range(2):
                            e = np.ravel_multi_index(
                                (p, *(x + t * P[mu])), (6, L, L, L, L)
                            )
                            D[i, j, e] = s * (1 if k < mu else -1)
                    x += P[k]
    for eps in product([0, 1], repeat=4):
        for k, l in product(range(2), repeat=2):
            F[
                np.ravel_multi_index(
                    (pairs.index(plane), *(eps + k * P[a1] + l * P[a2])),
                    (6, L, L, L, L),
                )
            ] += 1 / 16
    A = F - D.mean(axis=1).sum(axis=0)
    a = np.zeros_like(A).reshape((6, L, L, L, L))
    a[
        (pairs.index(plane),) + tuple(slice(2) if i in plane else 0 for i in range(4))
    ] = 1
    assert np.count_nonzero(divergence((16 * (A - a.ravel())).reshape(a.shape))) == 0
    return F, D - D.mean(axis=1, keepdims=True)


def project(f):
    L = round((len(f) / 6) ** 0.25)
    d = np.expm1(2j * np.pi * np.arange(L) / L)
    d = [d.reshape((1,) * k + (L,) + (1,) * (3 - k)) for k in range(4)]
    S = sum(abs(x) ** 2 for x in d)
    S[0, 0, 0, 0] = 1.0
    a = fftn(f.reshape((6,) + (L,) * 4), axes=(1, 2, 3, 4))
    b = np.zeros((4,) + (L,) * 4, dtype=complex)
    for u, (i, j) in zip(a, pairs):
        b[j] += d[i].conj() * u
        b[i] -= d[j].conj() * u
    return ifftn(
        np.stack([(d[i] * b[j] - d[j] * b[i]) / S for i, j in pairs]), axes=(1, 2, 3, 4)
    ).real.ravel()


def setup(L, plane=(0, 1)):
    F, D = data(L, plane)
    G = np.r_[project(F), [0.5] * 4]
    nu = G @ G

    def PP(y):
        p = np.r_[project(y[:-4]), y[-4:]]
        return p - G * (G @ p / nu)

    def grad(x):
        f, m = x[:-4], x[-4:, None] / 2
        M = np.exp(1j * (D @ f))
        z = M.mean(axis=1, keepdims=True)
        c = 4 * np.imag(M * (np.exp(-1j * m) - (z / abs(z)).conj())) / 16
        return np.r_[
            np.sin(f) + c.ravel() @ D.reshape(64, -1),
            -2 * np.imag(z * np.exp(-1j * m)).ravel(),
        ]

    return G / nu, D, PP, grad


def times(a, b, N=10):
    return [sum(a[i] * b[k - i] for i in range(k + 1)) for k in range(N + 1)]


def cos(a, N=10):
    r = [np.ones_like(a[1])] + [0] * N
    p = r
    for k in range(1, N // 2 + 1):
        p = times(p, times(a, a, N), N)
        r = [s + (-1) ** k * v / factorial(2 * k) for s, v in zip(r, p)]
    return r


def stats(L, plane=(0, 1)):
    e, D, PP, grad = setup(L, plane)

    def coeff(x, u):
        f = x[:-4]
        y = D @ f
        z = y - x[-4:, None] / 2
        diff = y[:, :, None] - y[:, None, :]
        v = u[:-4]
        w = D @ v
        a = w - u[-4:, None] / 2
        h = w[:, :, None] - w[:, None, :]
        V = (diff**2).mean(axis=(1, 2))
        c4 = -(z**3) / 6 + (diff**3).mean(axis=2) / 6 - y * V[:, None] / 4
        dc4 = (
            -(z**2) * a / 2
            + (diff**2 * h).mean(axis=2) / 2
            - w * V[:, None] / 4
            - y * (diff * h).mean(axis=(1, 2))[:, None] / 2
        )
        c6 = (
            z**5 / 120
            - (diff**5).mean(axis=2) / 120
            + (diff**3).mean(axis=2) * V[:, None] / 24
            - y * (3 * V**2 / 32 - (diff**4).mean(axis=(1, 2)) / 48)[:, None]
        )

        def cg(fl, c, m):
            return np.r_[fl + 4 * c.ravel() @ D.reshape(64, -1) / 16, m.mean(axis=1)]

        return cg(-(f**3) / 6, c4, z**3 / 3), cg(
            -(f**2) * v / 2 + f**5 / 120, c6 + dc4, z**2 * a - z**5 / 60
        )

    v = -PP(coeff(e, e * 0)[0])
    u = -PP(coeff(e, v)[1])
    residual = []
    for t in [0.1, 0.05]:
        a = t * e + t**3 * v + t**5 * u
        residual.append(np.linalg.norm(PP(grad(a))) / t**7)

    A = [0, e, 0, v, 0, u] + [0] * 5

    def ev(fn):
        return [fn(a) if k in [1, 3, 5] else 0 for k, a in enumerate(A)]

    C = cos(ev(lambda a: a[:-4]))
    b = ev(lambda a: D @ a[:-4] - a[-4:, None] / 2)
    m = cos(b)
    B = [
        np.mean(c, axis=(1, 2)) if k % 2 == 0 else 0
        for k, c in enumerate(
            cos(ev(lambda a: (D @ a[:-4])[:, :, None] - (D @ a[:-4])[:, None, :]))
        )
    ]
    s = [np.ones(4)]
    for k in range(1, 11):
        s.append((B[k] - sum(s[j] * s[k - j] for j in range(1, k))) / 2)
    cost = np.array(
        [0]
        + [-C[k].sum() + 4 * (s[k] - m[k].mean(axis=1)).sum() for k in range(2, 11, 2)]
    )
    y = [0] + [(-1) ** (j - 1) / factorial(2 * j) for j in range(1, 6)]
    p = y
    out = []
    for k in range(1, 6):
        out.append(cost[k] / p[k])
        cost -= out[-1] * np.array(p)
        p = times(p, y, 5)
    return {
        "side": L,
        "plane": plane,
        "coefficients": out,
        "quartic_at_two": sum(a * 2 ** (k + 1) for k, a in enumerate(out[:4])),
        "scaled_residuals": residual,
        "v_norm": np.linalg.norm(v),
        "u_norm": np.linalg.norm(u),
    }


def lift(L):
    e, D, PP, grad = setup(L)
    x = e * np.pi
    for i in range(90):
        f = x[:-4]
        y = D @ f
        z = y - x[-4:, None] / 2
        val = (1 - np.cos(f)).sum() + 4 * (
            abs(np.exp(1j * y).mean(axis=1)) - np.cos(z).mean(axis=1)
        ).sum()
        step = PP(grad(x))

        if np.linalg.norm(step) < 1.0e-12:
            break
        x -= step
    return {"side": L, "trial": val, "projected_gradient": np.linalg.norm(step)}


def m(x, y):
    a, b, c, d = x.T
    e, f, g, h = y.T
    return an.stack(
        [
            a * e - b * f - c * g - d * h,
            b * e + a * f + c * h - d * g,
            c * e + d * f + a * g - b * h,
            d * e - c * f + b * g + a * h,
        ],
        axis=1,
    )


def inv(x):
    return x * np.array([1, -1, -1, -1])


def lattice(L, periodic, plane=(0, 1)):
    """Full quaternion action with four middle links fixed at an antipodal product."""
    assert tuple(plane) in pairs and L >= 4
    sites = np.arange(L**4).reshape((L,) * 4)
    ids = np.stack([(4 * sites + i) for i in range(4)], axis=4)

    def edge(x, mu):
        return ids[(*x, mu)]

    unit = np.eye(4, dtype=int)
    squares = []
    for i, j in combinations(range(4), 2):
        ok = np.ones_like(sites, dtype=bool)
        if not periodic:
            for k in (i, j):
                ok.swapaxes(0, k)[-1] = False
        squares.append(
            np.stack(
                [
                    ids[..., i][ok],
                    np.roll(ids[..., j], -1, i)[ok],
                    np.roll(ids[..., i], -1, j)[ok],
                    ids[..., j][ok],
                ],
                axis=1,
            )
        )
    plaquettes = np.concatenate(squares).T

    def walk(x, eps):
        u = []
        for i, b in enumerate(eps):
            if b:
                u.append(edge(x, i))
                x = x + unit[i]
        return u

    paths = []
    i, j = plane
    for a, mu in [
        (0 * unit[i], i),
        (2 * unit[i], j),
        (2 * unit[j], i),
        (0 * unit[i], j),
    ]:
        a = a + (L - 4) // 2
        for eps in product([0, 1], repeat=4):
            mid = [edge(a + eps, mu), edge(a + eps + unit[mu], mu)]
            paths.append(
                walk(a, eps)
                + mid
                + [-1] * (4 - sum(eps))
                + [-1] * (4 - sum(eps))
                + walk(a + 2 * unit[mu], eps)[::-1]
            )
    mat = np.array(paths).T
    starts = np.array([1, 1, -1, -1])
    target = np.zeros((4, 4))
    target[:, 0] = np.cos(np.pi / 4)
    target[:, 1] = starts * np.sin(np.pi / 4)

    def terms(z, with_paths=False):
        x = z.reshape((-1, 3)) * 0.5
        c = an.sum(x * x, axis=1, keepdims=True)
        q = an.concatenate([1 - c, 2 * x], axis=1) / (1 + c)
        q = an.concatenate([q, an.array([[1.0, 0.0, 0.0, 0.0]])])
        a, b, c, d = [q[u] for u in plaquettes]
        v = m(a, b) - m(d, c)
        loops = 0.5 * an.sum(v * v)
        p = q[mat[0]]
        for k in range(1, 10):
            y = q[mat[k]]
            p = m(p, inv(y) if k >= 6 else y)
        center = an.mean(p.reshape((4, 16, 4)), axis=1)
        r = an.sqrt(an.sum(center**2, axis=1))
        diff = 4 * (r - an.sum(target * center, axis=1))
        if with_paths:
            return loops, diff, r, p.reshape((4, 16, 4))
        return loops, diff, r

    def cost(z):
        l, d, _ = terms(z)
        return l + an.sum(d)

    return value_and_grad(cost), terms


def find(L, seed):
    fun, _ = lattice(L, False)
    n = 4 * L**4
    x = (
        np.random.default_rng(seed).normal(size=(n, 3))
        * [0, 0.01, 0.04, 0.12, 0.17][seed % 5]
    )
    res = minimize(
        fun,
        x.reshape(-1),
        method="L-BFGS-B",
        jac=True,
        options={"ftol": 1e-14, "gtol": 1e-7, "maxiter": 180},
    )
    return {
        "side": L,
        "seed": seed,
        "trial": res.fun,
        "gradient": np.linalg.norm(res.jac),
        "iterations": res.nit,
    }


def d(a, i):
    return np.roll(a, -1, i) - a


def t(a, i):
    return np.roll(a, 1, i) - a


def divergence(x):
    b = np.zeros((4,) + x.shape[1:], dtype=x.dtype)
    for y, (i, j) in zip(x, pairs):
        b[j] += t(y, i)
        b[i] -= t(y, j)
    return b


def compact():
    """Check the infinite-volume Helmholtz projection with a finite trial."""
    n = 48
    c = 2**34
    F, _ = data(4)
    f = np.zeros((n,) * 4)
    core = (slice(n // 2 - 1, n // 2 + 3),) * 4
    f[core] = F[:256].reshape((4,) * 4)
    p = 2 - 2 * np.cos(2 * np.pi * np.arange(n) / n)
    l = sum(p.reshape((1,) * i + (n,) + (1,) * (3 - i)) for i in range(4))
    l[0, 0, 0, 0] = np.inf
    a = ifftn(fftn(f) / l).real
    del l
    r = abs(np.arange(n) - n // 2)
    r = np.maximum(np.minimum(1, (n // 2 - 2 - r) / (n // 4)), 0)
    r = 0.5 - 0.5 * np.cos(r * np.pi)
    for i in range(4):
        a *= r.reshape((1,) * i + (n,) + (1,) * (3 - i))
    a = np.rint(a * c).astype(np.int64)
    assert a.min() > -c and a.max() < c
    for i in range(4):
        assert np.all(a.swapaxes(i, 0)[[0, 1, -1, -2]] == 0)
    residual = (f * c).astype(np.int64) - sum(t(d(a, i), i) for i in range(4))
    eps = Q(51, 10000)
    error = Q(squares(residual), c * c)
    assert error < eps**2
    # dd* of the compact 01-form.
    b = [-t(a, 1), t(a, 0), None, None]
    zero = np.zeros_like(a)
    b[2] = b[3] = zero
    patch = []
    norm = 0
    four = six = 0
    peak = 0
    for i, j in pairs:
        field = d(b[j], i) - d(b[i], j)
        peak = max(peak, int(np.max(abs(field))))
        norm += squares(field)
        vals, cnts = np.unique(abs(field), return_counts=True)
        for x, y in zip(vals.tolist(), cnts.tolist()):
            four += x**4 * y
            six += x**6 * y
        patch.append(field[core].flatten())
    assert Q(4845, 10000) ** 2 < Q(norm, c * c) < Q(485, 1000) ** 2
    assert Q(peak, c) < Q(126, 1000)
    base = np.concatenate(patch).reshape((6,) + (4,) * 4)
    info = {}
    for plane in pairs:
        # Move the first two axes of the trial to the test plane.
        perm = list(plane) + [k for k in range(4) if k not in plane]
        arr = np.empty_like(base)
        for x, (i, j) in zip(base, pairs):
            u, v = perm[i], perm[j]
            arr[pairs.index(tuple(sorted((u, v))))] = (
                1 if u < v else -1
            ) * x.transpose(np.argsort(perm))
        info[str(plane)] = strip(
            plane, c, arr.ravel(), Q(norm, c**2), Q(four, c**4), Q(six, c**6), error
        )
    return {
        "size": n,
        "unit": c,
        "residual_squared": str(error),
        "projection_squared": str(Q(norm, c * c)),
        "trial_max": str(Q(peak, c)),
        "strips": info,
    }


def strip(plane, c, patch, w2, w4, w6, error):
    F, D = data(4, plane)
    QD = np.rint(D * 16).astype(np.int64).reshape(64, -1)
    assert np.all(QD / 16 == D.reshape(64, -1))
    gram = QD @ QD.T
    assert np.max(np.diag(gram)) * 10000 <= 201**2 * 256
    # Fraction-free positive definiteness by Schur complements.
    mat = (18 * 256 * np.eye(64, dtype=np.int64) - gram).astype(object)
    last = 1
    while len(mat) > 0:
        pivot = mat[0, 0]
        assert pivot > 0
        num = mat[1:, 1:] * pivot - np.outer(mat[1:, 0], mat[0, 1:])
        assert np.all(num % last == 0)
        mat = num // last
        last = pivot
    zz = QD @ patch
    norms = Q(squares(zz), 16 * (16 * c) ** 2)
    peaks = Q(int(max(abs(zz))), 16 * c)
    pw = Q(int((16 * F).astype(np.int64) @ patch), 16 * c)
    nu = 1 + 2 * pw - w2
    h = Q("1.23485")
    lam = Q(".00615")
    v = Q(1, 4) / h
    delta = Q(".0051") / nu + abs(1 / h - 1 / nu) + error
    z = np.array([Q(i, 16 * c) for i in zz.tolist()]).reshape((4, 16))
    y = z / h
    diff = y[:, :, None] - y[:, None, :]
    V = (diff**2).sum(axis=(1, 2)) / 256
    a = y - v
    c4 = -(a**3) / 6 + (diff**3).sum(axis=2) / (6 * 16) - y * V[:, None] / 4
    E4 = -w4 / (h**4 * 24) + 4 * (
        (diff**4).sum() / (256 * 48) - (V**2).sum() / 32 - (a**4).sum() / (16 * 24)
    )
    fine = np.array([Q(k, c) / h for k in patch.tolist()])
    # subtract a multiple of the normal, then allow for the norm of the error
    extra = c4.ravel() @ QD / 64
    mag = ((a**3).sum(axis=1) / 48 + lam * 2 * v) ** 2
    norm2 = (
        w6 / h**6 / 36
        - lam * w4 / h**4 / 3
        + lam**2 * w2 / h**2
        + mag.sum()
        + (extra * (extra + 2 * (-(fine**3) / 6 + lam * fine))).sum()
    )
    # A compact Cartan trial (10/13) dd* X.
    r = Q(10, 13)
    m = (1 - r * pw) / 4
    b = r * z
    c2 = (w2 * r**2 + 16 * m**2) / 2
    c4 = (-w4 * r**4 + 4 * (b**4 - (b - m) ** 4).sum() / 16) / 24
    c6 = (w6 * r**6 + 4 * ((b - m) ** 6).sum() / 16) / 720 + 4 * sum(
        (sum(abs(x) ** 3) / (16 * 6)) ** 2 for x in b
    )
    assert Q("1.23482") < nu < nu + error < h
    assert delta < Q(".0042") and norm2 < Q(".0042") ** 2
    assert abs(E4 + Q(".001243")) < Q(".000001")
    assert norms < Q(".062") ** 2 and peaks < Q(".031")
    assert c2 < Q(".405156") and c4 < Q("-.0012848") and c6 < Q(".000001983")
    assert max(abs(b.ravel())) * 4 < 1
    return {
        "gram_last_minor": last,
        "projection_lower": str(nu),
        "energy_four": str(E4),
        "gradient_squared": str(norm2),
        "trial_poly": list(map(str, [c2, c4, c6])),
    }


def transverse_variance():
    """Pay for every ordered strip by physical plaquette parity.

    Each column is one of the sixteen common translations. Each row
    records one plaquette in the strip that advances a prefix by one bit.
    Absolute values are taken only after centering the rows.
    """
    labels = list(product(range(2), repeat=4))
    ids = [(i, j, e) for i, j in pairs for e in labels]
    K = np.zeros((96, 96), dtype=np.int64)
    for mu in range(4):
        B = []
        src = []
        for k in range(4):
            if k == mu:
                continue
            for pref in product(range(2), repeat=k):
                for t in (0, 1):
                    y = list(pref) + [0] * (4 - k)
                    y[mu] ^= t
                    src.append(ids.index((*sorted((mu, k)), tuple(y))))
                    B.append([int(e[:k] == pref and e[k]) for e in labels])
        B = np.array(B, dtype=np.int64)
        B = 16 * B - np.sum(B, axis=1, keepdims=True)
        assert np.all((B @ B.T) % 16 == 0)
        G = abs(B @ B.T // 16)
        J = np.eye(96, dtype=np.int64)[src]
        K += J.T @ G @ J
    K = K.astype(object)
    assert (K.T == K).all()
    v = np.ones(96, dtype=object)
    for _ in range(32):
        v = K @ v + 1
    assert np.all(v > 0) and np.all(50 * (K @ v) <= 91 * 256 * v)
    return {
        "iterations": 32,
        "max_row": str(max(Q(a, 256 * b) for a, b in zip(K @ v, v))),
    }


def coefficients():
    # By the residual and strip tests. Norms on row variables use average per edge.
    eps = Q(".0051")
    lo = Q("1.23482")
    hi = Q("1.23485")
    assert Q("1.229") < lo < hi < Q("1.241")
    assert (Q(".485") + eps) / lo < Q(".4")
    assert (Q(".126") + eps) / lo < Q(".11")
    assert (Q(".062") + Q("1.061") * eps) / lo < Q(".056")
    assert (Q(".031") + Q("2.01") * eps) / lo < Q(".04")
    m = 1 / (4 * lo)
    assert (1 / (4 * hi)) > Q(".20")
    assert Q(".056") ** 2 + 4 * m**2 < Q(".412") ** 2
    assert m + Q(".04") < Q(".245")
    assert Q("2.01") ** 2 + Q(".5") ** 2 < Q("2.2") ** 2
    assert 2 * Q(".056") ** 2 < Q(".08") ** 2 and Q(18, 16) < Q("1.061") ** 2

    def bound(row, d):
        b, c, g, h = map(Q, row)
        out = [Q(0)] * 4
        for j in range(min(3, d) + 1):
            vals = [b / c] * (d - j) + [g / h] * j
            out[j] = (
                comb(d, j) * prod(sorted(vals)[:2]) * c ** (d - j) * h**j / factorial(d)
            )
        return out

    f = (".4", ".11", 1, 1)
    s = (".412", ".245", "1.061", "2.2")
    r = (".08", ".08", "1.5", "4.2")
    A = {}
    D = {}
    for k in range(1, 6):
        pairs = [times(A[j], A[k - j], 3) for j in range(1, k)]
        A[k] = [
            (b + sum(p[i] for p in pairs)) / 2 for i, b in enumerate(bound(r, 2 * k))
        ]
        D[k] = [
            x + 4 * (y + z) for x, y, z in zip(bound(f, 2 * k), bound(s, 2 * k), A[k])
        ]
    r = Q(".0042")
    assert D[2][2] < Q(".089") and Q(".901") ** 2 > 1 / lo
    assert r + (2 * D[2][2] + Q(".00615")) * r < Q(".005")
    assert r * (r + Q(".00615") * Q(".901")) + D[2][2] * r**2 < Q(".000043")
    v = Q(".005")
    u = D[3][1] + 2 * D[2][2] * v
    assert u < Q(".00095")
    loss = [
        Q(".001287"),
        4 * A[3][0] + v**2 / 2,
        D[4][0] + D[3][1] * v + D[2][2] * v**2,
        D[5][0] + D[4][1] * v + D[3][2] * v**2 + D[2][3] * v**3 + u**2 / 2,
    ]
    rates = [Q(".001287"), Q(".0000126"), Q(".0000025"), Q(".00000058")]
    assert all(a <= b for a, b in zip(loss, rates)), list(map(float, loss))
    # Coefficients of arccos(1-y)^2.
    y = [Q(0), Q(2), Q(1, 3), Q(4, 45), Q(1, 35), Q(16, 1575)]
    p = y
    lower = [b / (2 * hi) for b in y]
    upper = [b / (2 * lo) for b in y]
    for j, t in enumerate(rates):
        p = times(p, y, 5)
        lower = [a - t * b for a, b in zip(lower, p)]
        upper = [a + ([Q("-.001198"), D[3][0], t, t][j]) * b for a, b in zip(upper, p)]
    assert Q(".00382") < lower[5] < upper[5] < Q(".00396")
    assert sum(b * 2**j for j, b in enumerate(upper[:5])) < Q("2.60")
    assert sum(b * 2**j for j, b in enumerate(lower[:5])) > Q("2.586")
    # Replace theta^2 by an endpoint majorant. Verify the inequality for
    # three simultaneous marks by positive Bernstein coefficients.
    z = (
        y[:5]
        + [(Q("3.141593") ** 2 - sum(b * 2**j for j, b in enumerate(y[:5]))) / 32]
        + [Q(0)] * 10
    )
    z2 = times(z, z, 15)
    z3 = times(z2, z, 15)
    poly = [
        3 * x - 2 * (Q(".405156") * a - Q(".0012848") * b + Q(".000001983") * c)
        for x, a, b, c in zip(lower[:5] + [Q(0)] * 11, z, z2, z3)
    ]
    bs = [
        sum(
            Q(comb(k, j), comb(14, j)) * p * 2**j for j, p in enumerate(poly[1 : k + 2])
        )
        for k in range(15)
    ]
    assert min(bs) > Q(".002")
    return {
        "energy_bounds": list(map(str, rates)),
        "lower": [float(x) for x in lower[1:]],
        "upper": [float(x) for x in upper[1:]],
        "min_bernstein": float(min(bs)),
        "slope_lower": str(1 / hi),
        "slope_upper": str(1 / lo),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    opt = parser.parse_args()
    result = {
        "certificate": {
            "variance": transverse_variance(),
            "projection": compact(),
            "series": coefficients(),
        },
        "numerical": {
            "periodic": [stats(i, plane) for i in (8, 12, 16) for plane in pairs],
            "antipode": [lift(i) for i in (8, 12, 16)],
            "open_box": [find(i, j) for i in (4, 6, 8) for j in (0, 1)],
        },
    }
    report = json.dumps(result, sort_keys=True, indent=2, allow_nan=False) + "\n"
    if opt.output:
        opt.output.write_text(report)
    print(report, end="")


if __name__ == "__main__":
    main()
