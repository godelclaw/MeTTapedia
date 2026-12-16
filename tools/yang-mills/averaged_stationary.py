"""Stationary angular coefficients for the averaged SU(2) plaquette.

Run python3 averaged_stationary.py --output averaged_stationary_results.json
next to averaged_regeneration.py. The heat quadrature proposes a compact
trial. After rounding, all residuals, stencils, row bounds, and coefficient
intervals use integers or fractions. The comparison beyond the sixth
projection and its applicability to Wilson integrals are analytic arguments
in the text. No finite periodic inverse is used.
"""

import argparse
import json
from collections import Counter
from fractions import Fraction as Q
from math import comb, factorial, isqrt, prod
from pathlib import Path

import numpy as np
from averaged_regeneration import boundary, pairs, strips
from scipy.special import ive

if not __debug__:
    raise RuntimeError("Enable assertions for the certificate.")


def up(x, places=10):
    t = 10**places
    return Q(-(-x * t // 1), t)


def root(x, places=10):
    t = 10**places
    assert x >= 0
    return Q(isqrt(int(x * t * t)) + 1, t)


def heat(m):
    """Separable inverse-Laplacian trial. The two tent axes come first."""
    n = 2**m
    step = 0.48
    ts = np.arange(-22, round((np.log(n * n) + 9) / step)) * step
    time = np.exp(ts)
    a = np.arange(-56 * n, 58 * n + 1)
    K = ive(np.abs(a[None, :]), 2 * time[:, None])
    w = np.clip((56 * n - 2 - np.abs(a)) / (27 * n), 0, 1)
    w = (1 - np.cos(w * np.pi)) / 2
    b = np.ones(n, dtype="int64")
    t = np.convolve(b, b)

    def conv(t):
        return np.array([np.convolve(z, t, mode="full")[: len(a)] for z in K]) * w

    H = 2**36
    c, d = conv(t) * H, conv(b) * H
    assert all(np.isfinite(v).all() and np.max(np.abs(v)) < 2**44 for v in (c, d))
    T = np.vstack([(a >= 0) * np.maximum(0, n - np.abs(a - n + 1)), np.rint(c)]).astype(
        "int64"
    )
    B = np.vstack([(a >= 0) * (a < n), np.rint(d)]).astype("int64")
    J = 2**48
    coef = [1] + [Q(round(step * q * J), J * H**4) for q in time]
    assert all(not x[:, [0, 1, -1, -2]].any() for x in (T, B))

    def trials(c):
        return [c, 2 * c - np.roll(c, 1, 1) - np.roll(c, -1, 1)]

    def dot(M):
        # Exact int64 blocks. Merge in arbitrary precision before multiplying Grams.
        lo = M % 2**22
        hi = M // 2**22
        for z in (lo, hi):
            assert M.shape[1] * int(abs(z).max()) ** 2 < 2**63
        mix = (lo @ hi.T).astype(object)
        return (
            (lo @ lo.T).astype(object)
            + (mix + mix.T) * 2**22
            + (hi @ hi.T).astype(object) * 2**44
        )

    N = len(coef)
    GT, GB = (dot(np.vstack(trials(x))).reshape(2, N, 2, N) for x in (T, B))
    p = GT[0, :, 0, :]
    q = GB[0, :, 0, :]
    PT = GT[0, :, 1, :]
    QB = GB[0, :, 1, :]
    assert (PT == PT.T).all() and (QB == QB.T).all()
    # inner products with the fine projected source
    t0 = 2 * p[0] * PT[0] * q[0] ** 2
    t1 = 2 * q[0] * QB[0] * p[0] ** 2
    h = 2 * (GT[1, :, 1, :] * p + PT**2) * q**2
    g = 2 * (GB[1, :, 1, :] * q + QB**2) * p**2
    ij = 4 * PT * QB * p * q
    z = np.array(coef, dtype=object)
    z[0] = 0
    cross = (t0 @ z) / n**8
    trial = (z @ (h + ij) @ z) / n**8
    residual = (
        Q(p[0, 0] ** 2 * q[0, 0] ** 2) - 2 * (t0 + t1) @ z + z @ (h + g + 2 * ij) @ z
    ) / n**8
    lo = 2 * cross - trial + Q(8, 9) * (1 - Q(1, n**2)) + Q(16, 45) * (1 - Q(1, n**4))
    assert 0 < residual < Q(".00043") ** 2
    return z[1:], T[1:], B[1:], lo, residual


def patch(m, k, proposal):
    """Potential at the last two layers, via one-dimensional sums."""
    z, T, B, _, _ = proposal
    n = 2**m
    r = 2 ** (m - k)
    size = 2 ** (k + 1)
    x = np.arange(size + 2)
    b = np.ones(r, dtype="int64")
    t = np.convolve(b, b)

    # axis 0,1; link potential in direction 1
    def at(c, w):
        y = c[:, 56 * n + x[:, None] * r + np.arange(len(w))]
        assert len(w) * int(abs(y).max()) * int(w.max()) < 2**63
        return (y @ w).astype(object)

    target = 2**k

    def old(s, u):
        return (
            np.maximum(0, target - np.abs(s - target + 1))
            if u
            else (s >= 0) * (s < target)
        )

    def link(fn):
        A, C, E = fn
        return (
            A[:, None, None, None]
            * C[None, :, None, None]
            * (E[:, None] * E[None, :])[None, None, :, :]
        )

    P = at(np.roll(T, 1, 1) - T, b)
    R = at(T, t)
    V = at(B, b)
    unit = 2**48 * 2 ** (36 * 4)
    coeff = [int(h * unit) for h in z]
    assert all(c == a * unit for c, a in zip(coeff, z))
    G = sum(c * link(row) for c, row in zip(coeff, zip(P, R, V)))
    E = G * Q(1, unit * n**4 * r**4)
    Q0 = old(x, 1).astype(object)
    Q1 = old(x - 1, 1).astype(object) - Q0
    Q2 = old(x, 0).astype(object)
    for i in range(m - k):
        y = 4**i
        M = Q0 - Q(y - 1, 6 * y) * (2 * Q0 - old(x - 1, 1) - old(x + 1, 1))
        E += link([Q1, M, Q2]) * Q(1, 4 * y * target**4)
    den = 6 * unit * n**4 * r**4
    E = E * den
    assert all(v.denominator == 1 for v in E.flat)
    return np.frompyfunc(int, 1, 1)(E), den


def plane(k, rc, trial):
    a, b = rc
    rest = [i for i in range(4) if i not in rc]
    Z = trial[0].transpose(np.argsort([a, b] + rest))
    J = {a: -Z.swapaxes(a, b), b: Z}
    if k == 1:
        edges = [tuple(z[:-1]) for z in boundary((pairs.index(rc), 0, 0, 0, 0))]
    else:
        edges = [(i, *x) for i in range(4) for x in np.ndindex(*(2**k,) * 4)]
    # Curl first. All unused plaquettes have integer value zero here.
    field = np.zeros((6,) + (2 ** (k + 1) + 1,) * 4, dtype=object)
    for i, j in pairs:
        for axis, h, sign in ((i, j, 1), (j, i, -1)):
            if h in J:
                field[pairs.index((i, j))] += (
                    sign * np.diff(J[h], axis=axis)[(slice(0, field.shape[1]),) * 4]
                )
    y = []
    origin = [center((i, 0, 0, 0, 0)) for i in range(4)]
    for i, *x in edges:
        loc = field[(slice(None), *(slice(2 * c, 2 * c + 3) for c in x))]
        for row in origin[i]:
            y.append(sum(v * loc[key] for key, v in row.items()))
    if k == 1:
        assert len(set(map(abs, y))) == 1
    return Q(max(abs(v) for v in y), 16 * trial[1]), Q(
        sum(v * v for v in y), 16 * (16 * trial[1]) ** 2
    )


def center(e):
    rows = []
    total = Counter()
    for path in strips(e):
        row = Counter()
        for *key, v in path:
            row[tuple(key)] += v
        rows.append(row)
        total.update(row)
    assert len(rows) == 16
    return [
        {p: 16 * r[p] - v for p, v in total.items() if 16 * r[p] != v} for r in rows
    ]


def links(row):
    out = Counter()
    for q, b in row.items():
        for *p, v in boundary(q):
            out[tuple(p)] += b * v
    return {p: a for p, a in out.items() if a}


def blocks(rows):
    # Sum absolute Gram entries over every even displacement.
    dual = {}

    def phase(p):
        return (p[0], *(i % 2 for i in p[1:]))

    for j, row in enumerate(rows):
        for p, v in row.items():
            dual.setdefault(phase(p), []).append((j, p[1:], v))
    g = np.zeros((len(rows), len(rows)), dtype=object)
    for j, row in enumerate(rows):
        c = Counter()
        for p, v in row.items():
            for i, b, y in dual[phase(p)]:
                c[i, tuple(x - z for x, z in zip(p[1:], b))] += v * y
        for (i, _), v in c.items():
            g[j, i] += abs(v)
    assert (g == g.T).all()
    return g


def test(A, b):
    # The induced infinity norm of a high even power bounds the spectral radius.
    for _ in range(5):
        A = A @ A
    assert int(max(abs(A).sum(1))) < b**32


def gram():
    rows = [row for i in range(4) for row in center((i, 0, 0, 0, 0))]
    adj = [links(r) for r in rows]

    def square(row):
        return sum(u * u for u in row.values())

    assert max(sum(abs(z) for z in v.values()) for v in rows) == 102
    for v, w in zip(rows, adj):
        assert square(v) < (16 * Q("2.01")) ** 2
        assert square(w) < (16 * Q("2.65")) ** 2
        assert square(v) + Q(square(w), 3) < (16 * Q("2.53")) ** 2
    test(blocks(rows), 4096 * Q("1.35") ** 2)
    test(blocks(adj), 4096 * Q(3) ** 2)

    def inner(rs):
        return np.array(
            [[sum(a[k] * b[k] for k in a.keys() & b.keys()) for b in rs] for a in rs],
            dtype=object,
        )

    for i in range(6):
        final = [r for *p, _ in boundary((i, 0, 0, 0, 0)) for r in center(p)]
        test(
            3 * inner(final) + inner([links(w) for w in final]),
            3 * 4096 * Q("1.35") ** 2,
        )
    assert Q("1.35") ** 2 + 3 < Q("2.2") ** 2
    assert Q("2.53") ** 2 + Q(1, 4) < Q("2.58") ** 2


def projections(m):
    # At m=6, include all remaining layers in the errors.
    a = heat(m)
    _, _, _, lo, r2 = a
    eps = root(r2)
    tail = Q(1, 3 * 4**m) if m == 6 else Q(0)
    hi = lo + r2 + 4 * tail
    assert Q("1.386") < lo < hi < Q("1.3945")
    out = {"residual_norm_upper": str(eps), "variance": [str(-up(-lo)), str(up(hi))]}
    for k in (1, 2):
        test_field = patch(m, k, a)
        p, s = zip(*(plane(k, rc, test_field) for rc in pairs))
        e = tail * 4**k * root(Q(8, 3 * 4**k) + Q(4, 3 * 16**k))
        peak = (max(p) + Q("2.01") * eps + Q("2.65") * e) / lo
        norm_error = (Q("1.35") * eps + 3 * e) / lo
        norm = root(max(s)) / lo + norm_error
        if k == 1:
            assert peak < Q(".033") and norm < Q(".065")
            assert norm_error < Q(".002") and max(p) < lo * Q(".032")
        else:
            assert peak < Q(".022") and norm < Q(".086")
        out["strip_" + str(k)] = [str(up(peak)), str(up(norm)), str(up(norm_error))]
    return out


def angular(lo, hi, last, second, depth):
    """Absolute angular coefficient bounds including both minimizing shifts."""
    u = Q("1.386")
    mass = root(Q("1.3945") - Q(8, 9) * Q(63, 64) - Q(16, 45) * Q(4095, 4096))
    assert mass / u < Q(".301") and 1 / (64 * u) < Q(".0113")
    assert Q("1.35") * (mass + Q(4, 3) * root(Q(8, 192) + Q(4, 12288))) / u < Q(".664")
    assert Q("6.375") * Q(7, 6) / (64 * u) < Q(".084")

    def bound(b, c, g, h, n, j):
        # Use the two most favorable square-summable factors.
        p = prod(sorted([b / c] * (n - j) + [g / h] * j)[:2])
        return p * c ** (n - j) * h**j * comb(n, j) / factorial(n)

    f = mass / lo
    a = 1 / (4**depth * lo)

    def base(n, j):
        return bound(f, a, Q(1), Q(1), n, j)

    H = a * a / 2
    grad = a * a * f / 6
    quartic = f * f * a * a / 24
    upper = Q(0)
    # A=mean cos Y and B=mean sin Y. Up to degree ten the radial term is A+B^2/(2A).
    add = {
        4: 0,
        6: Q(1, 36),
        8: Q(1, 360) + Q(1, 72),
        10: Q(1, 14400) + Q(1, 15120) + Q(1, 720) + Q(7, 864),
    }
    V = {
        (n, j): base(n, j)
        for n, j in [(4, 3), (6, 0), (6, 1), (6, 2), (8, 0), (8, 1), (10, 0)]
    }
    for k, data in enumerate((last, second, None), start=1):
        m = 1 / (4 * 8 ** (k - 1) * lo)
        r = root(Q(8, 3 * 4 ** (k - 1)) + Q(4, 3 * 16 ** (k - 1))) / (4 * lo)
        if data:
            c, y, err = map(Q, data)
        else:
            c, y = Q(".084"), Q(".664")
        g = Q("1.35") if k == 1 else Q("2.2")
        z = c + m
        geom = Q(16, 15) if k == 3 else 1
        H += geom * 2 * z * z * g * g
        central = (c + Q(".032")) * err if k == 1 else c * y
        grad += geom * root(
            (2 * m * (m * y + central) * g) ** 2
            + (r * m * m / 3 + (m + c / 3) * c * y) ** 2
        )
        quartic += geom * (r * r * m * m + (6 * m * m + 4 * m * c) * y * y) / 6
        upper += geom * Q(2, 3) * m * c * y * y
        if k == 1:
            upper -= Q(2, 3) / (4 * hi) ** 4
        for n, j in V:
            W = bound(root(r * r + y * y), z, g, Q("2.58"), n, j)
            Y = bound(y, c, g, Q("2.53"), n, j)
            part = 4 * W + (4 + 2 * add[n] * factorial(n)) * Y
            if (n, j) == (4, 3):
                part = 4 * g * g * (Q("2.58") * z + Q("2.53") * c) / 6
            V[n, j] += (Q(4, 3) if k == 3 else 1) * part
    assert upper < 0
    v = root(grad**2 - 16 * lo * upper**2)
    shift = V[6, 1] + H * v
    b8 = V[8, 0] + V[6, 1] * v + H * v**2 / 2
    b10 = V[10, 0] + V[8, 1] * v + V[6, 2] * v**2 + V[4, 3] * v**3 + shift**2 / 2
    even = [
        (1 / (2 * hi), 1 / (2 * lo)),
        (-quartic, upper),
        (-V[6, 0] - v**2 / 2, V[6, 0]),
        (-b8, b8),
        (-b10, b10),
    ]
    weights = [Q(16, 1575), Q(164, 945), Q(26, 15), Q(32, 3), Q(32)]
    five = [sum(t * w for t, w in zip(side, weights)) for side in zip(*even)]
    return {
        "angle": [[str(-up(-a)), str(up(b))] for a, b in even],
        "fifth": [str(-up(-five[0])), str(up(five[1]))],
        "majorants": {
            key: str(up(z))
            for key, z in dict(
                grad=grad,
                H=H,
                v=v,
                u=shift,
                **{f"V{n}_{j}": c for (n, j), c in V.items()},
            ).items()
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    gram()
    out = {}
    for m in range(3, 7):
        a = projections(m)
        a.update(angular(*map(Q, a["variance"]), a["strip_1"], a["strip_2"], m))
        b1, b2 = map(Q, a["angle"][1])
        assert -Q(".000937") <= b1 <= b2 <= -Q(".000596")
        for key, bound in zip(
            ("grad", "H", "V4_3", "V6_0", "V6_1", "V6_2", "V8_0", "V8_1", "V10_0"),
            (
                ".009414",
                ".261",
                "3.183",
                ".0000035",
                ".000073",
                ".000638",
                ".0000000083",
                ".00000022",
                ".0000000001",
            ),
        ):
            assert Q(a["majorants"][key]) <= Q(bound)
        assert Q(".00311") < Q(a["fifth"][0]) < Q(a["fifth"][1]) < Q(".00385")
        out[str(m) if m < 6 else "6_and_above"] = a
    args.output.write_text(json.dumps(out, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    main()
