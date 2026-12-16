"""Finite enclosures for regeneration of a Wilson plaquette after two blockings.

Run python3 averaged_regeneration.py --output averaged_regeneration_results.json
next to averaged_bulk.py. The only floating point proposal is a compact
Poisson trial. All checks use integers, including the sparse stencil tests,
or rational arithmetic. No inverse on a finite periodic box is certified.
"""

import argparse
import json
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod
from pathlib import Path

import numpy as np
from scipy.fft import fftn, ifftn
from scipy.sparse import bmat, coo_matrix, csr_matrix

from averaged_bulk import d, data, pairs, t, times
from averaged_connected import ct, curl, flux16t, squares

if not __debug__:
    raise RuntimeError("Enable assertions to run the certificates.")

UNIT = 2**34
SHAPE = (6,) + (8,) * 4
BITS = list(product((0, 1), repeat=4))
DIRS = np.eye(4, dtype=np.int64)


def compact():
    """Error in the projected twice-averaged face, with zero boundary layers."""
    n = 60
    f = np.zeros((n,) * 4)
    core = (slice(n // 2 - 3, n // 2 + 5),) * 4
    src = np.zeros((6,) + (2,) * 4, dtype=np.int64)
    src[0, 0, 0, 0, 0] = 1
    f[core] = flux16t(flux16t(src))[0] / 256
    p = 2 - 2 * np.cos(2 * np.pi * np.arange(n) / n)
    l = sum(p.reshape((1,) * i + (n,) + (1,) * (3 - i)) for i in range(4))
    l[0, 0, 0, 0] = np.inf
    a = ifftn(fftn(f) / l).real
    del l
    r = abs(np.arange(n) - n // 2)
    r = np.clip((n // 2 - 2 - r) / (n // 4), 0, 1)
    r = 0.5 - 0.5 * np.cos(r * np.pi)
    for i in range(4):
        a *= r.reshape((1,) * i + (n,) + (1,) * (3 - i))
    assert np.isfinite(a).all() and np.max(np.abs(a)) < 0.9
    a = np.rint(a * UNIT).astype(np.int64)
    for i in range(4):
        assert not a.swapaxes(i, 0)[[0, 1, -1, -2]].any()
    residual = (f * UNIT).astype(np.int64) - sum(t(d(a, i), i) for i in range(4))
    error = Q(squares(residual), UNIT**2)
    b = [-t(a, 1), t(a, 0), None, None]
    b[2] = b[3] = np.zeros_like(a)
    patch = []
    w2 = w4 = w6 = peak = 0
    for i, j in pairs:
        field = d(b[j], i) - d(b[i], j)
        peak = max(peak, int(np.max(abs(field))))
        w2 += squares(field)
        vals, cnts = np.unique(abs(field), return_counts=True)
        for x, y in zip(vals.tolist(), cnts.tolist()):
            w4 += x**4 * y
            w6 += x**6 * y
        patch.append(field[core].copy())
    patch = np.stack(patch)
    h2 = Q(w2, UNIT**2)
    pf = Q(int(np.sum(flux16t(flux16t(src)) * patch)), UNIT * 256)
    lo = Q(19, 16) + 2 * pf - h2
    assert error < Q(".0128") ** 2
    assert h2 < Q(".415") ** 2 and Q(peak, UNIT) < Q(".037")
    assert Q("1.3595") < lo < lo + error < Q("1.3597")
    assert Q(19, 16) + h2 < Q("1.3598")
    return patch, (lo, error, h2, Q(w4, UNIT**4), Q(w6, UNIT**6))


def sparse_map(rows):
    cols = {}
    a = []
    b = []
    c = []
    for i, row in enumerate(rows):
        for *p, k in row:
            key = tuple(p)
            a.append(i)
            b.append(cols.setdefault(key, len(cols)))
            c.append(k)
    return coo_matrix(
        (np.array(c, dtype=np.int64), (a, b)), shape=(len(rows), len(cols))
    ).tocsr(), list(cols)


def boundary(j):
    a, b = pairs[j[0]]
    x = np.array(j[1:])
    return [(a, *x, 1), (b, *(x + DIRS[a]), 1), (a, *(x + DIRS[b]), -1), (b, *x, -1)]


def tiles(j):
    a, b = pairs[j[0]]
    x = np.array(j[1:]) * 2
    return [
        (j[0], *(x + bit + s * DIRS[a] + r * DIRS[b]), 1)
        for bit in BITS
        for s, r in product(range(2), repeat=2)
    ]


def strips(e):
    a = e[0]
    for bit in BITS:
        x = np.array(e[1:]) * 2
        row = []
        for b, flag in enumerate(bit):
            if not flag:
                continue
            if b != a:
                for m in (0, 1):
                    row.append(
                        (
                            pairs.index(tuple(sorted((a, b)))),
                            *(x + m * DIRS[a]),
                            1 if b < a else -1,
                        )
                    )
            x += DIRS[b]
        yield row


def stencils(plane):
    """Integer matrix 256 D acting on (fine curvature, twice the first noise)."""
    F, D = data(4, plane)
    q = coo_matrix(np.rint(D.reshape(64, -1) * 16).astype(np.int64))
    assert np.array_equal(q.toarray() / 16, D.reshape(64, -1))
    root = np.unique(np.r_[q.col, np.flatnonzero(F)])
    q = q.tocsr()[:, root]
    rs = list(zip(*np.unravel_index(root, (6, 4, 4, 4, 4))))
    dc, edges = sparse_map([boundary(j) for j in rs])
    # Check the ordered common-endpoint paths independently of the strip rows.
    # Some boundaries of strip unions introduce extra links. Their late
    # columns must vanish. Keeping their normalized kernels costs nothing.
    links = set()
    rows = []
    for a, *x, sign in boundary((pairs.index(plane), 0, 0, 0, 0)):
        for bit in BITS:
            y = np.array(x) * 2
            row = []
            for b, d0 in enumerate(bit):
                if d0:
                    row.extend([(b, *y, sign), (b, *(y + DIRS[a] * 2), -sign)])
                    y += DIRS[b]
            row.extend([(a, *y, sign), (a, *(y + DIRS[a]), sign)])
            links.update(tuple(z[:-1]) for z in row)
            rows.append(row)
    assert links <= set(edges) and len(edges) <= 144
    path = np.zeros((4, 16, len(edges)), dtype=np.int64)
    for k, row in enumerate(rows):
        for *e, j in row:
            path[k // 16, k % 16, edges.index(tuple(e))] += j
    assert np.array_equal(
        (16 * path - path.sum(axis=1, keepdims=True)).reshape(64, -1),
        (q @ dc).toarray(),
    )
    assert np.array_equal(path.sum(axis=(0, 1)), dc.T @ (F[root] * 16).astype(np.int64))
    w, fs = sparse_map([tiles(j) for j in rs] + [z for e in edges for z in strips(e)])
    B, w = w[: len(rs)], w[len(rs) :]
    agg = csr_matrix(
        (
            np.ones(16 * len(edges), dtype=np.int64),
            (np.arange(len(edges)).repeat(16), np.arange(len(edges) * 16)),
        )
    )
    w = 16 * w - agg.T @ (agg @ w)
    A = bmat(
        [
            [16 * w, csr_matrix((w.shape[0], len(edges)), dtype=np.int64)],
            [q @ B, 8 * (q @ dc)],
        ],
        format="csr",
    )
    jj = np.ravel_multi_index(tuple(np.array(fs).T), SHAPE)
    v = (F[root] * 16).astype(np.int64)
    assert np.array_equal(v / 16, F[root])
    noise = dc.T @ v
    src = np.zeros((6,) + (2,) * 4, dtype=np.int64)
    src[pairs.index(plane), 0, 0, 0, 0] = 1
    t1 = flux16t(src)
    t0 = flux16t(t1)
    assert np.array_equal(B.T @ v, t0.ravel()[jj]) and t0.sum() == int((B.T @ v).sum())
    assert max(abs(noise)) == 2 and squares(noise) == 192
    fixture = np.zeros((4,) + (8,) * 4, dtype=np.int64)
    fixture[tuple(np.array(edges).T)] = noise
    extended = np.zeros(SHAPE, dtype=np.int64)
    extended[:, :4, :4, :4, :4] = t1
    assert np.array_equal(ct(extended), fixture)
    dd = curl(fixture)
    assert np.max(abs(dd)) == 8
    assert np.max(abs(dd[(abs(dd) != 8)])) <= 2
    assert np.count_nonzero(abs(dd) == 8) == np.count_nonzero(abs(dc @ noise) == 8)
    # An explicit coexact link field, with unit amplitude before rescaling.
    # All rows for the outgoing face have the same symmetric spread.
    assert squares(dd) == 800
    residual = (q @ (dc @ noise)).reshape(4, 16)
    assert np.all(abs(residual) == 16) and np.all(residual.sum(axis=1) == 0)
    # The incoming face displaced by one unit on each of the two axes.
    j = np.ravel_multi_index(
        (pairs.index(plane), *(DIRS[plane[0]] + DIRS[plane[1]])), (6, 4, 4, 4, 4)
    )
    return A, B, dc, jj, noise, root.tolist().index(j)


def norm_check(a):
    assert a.dtype == np.int64 and np.max(abs(a).sum(axis=1)) < 8192
    b = abs(a @ a.T)
    assert np.max(b.sum(axis=1)) < 8 * 2**20
    v = np.full(a.shape[0], 65536, dtype=np.int64)
    for i in range(8):
        assert v.max() < 2**36
        v = np.maximum((b @ v) // 2**20, 65536)
    assert v.max() < 2**36
    return max(Q(x, 2**20 * y) for x, y in zip((b @ v).tolist(), v.tolist()))


def check(plane, base, sums):
    lo, _error, h2, h4, h6 = sums
    perm = list(plane) + [k for k in range(4) if k not in plane]
    arr = np.empty_like(base)
    for x, (i, j) in zip(base, pairs):
        u, v = perm[i], perm[j]
        arr[pairs.index(tuple(sorted((u, v))))] = (1 if u < v else -1) * x.transpose(
            np.argsort(perm)
        )
    A, B, dc, jj, noise, probe = stencils(plane)
    joint = norm_check(A)
    early = norm_check(A[:-64])
    late = norm_check(A[-64:])
    assert joint < Q("1.36") ** 2 and early < Q("1.30") ** 2 and late < Q("1.13") ** 2
    assert int(np.max(A.power(2).sum(axis=1))) < Q("2.09") ** 2 * 256**2
    w = arr.ravel()[jj]
    u = np.r_[w, noise * (UNIT // 32)]
    cols = B @ w + dc @ noise * (UNIT // 4)
    local = Q(int(np.max(abs(cols))), UNIT * 16)
    assert cols[probe] == np.max(abs(cols))
    assert Q(".208") < local < Q(".209")
    # Outside the patch the noise term costs at most 2/64.
    assert 4 * Q(".037") + Q(2, 64) < local
    assert (local + Q(3, 4) * Q(".0128")) / lo < Q(".161")
    assert (local - Q(3, 4) * Q(".0128")) / Q("1.3597") > Q(".145")
    assert np.max(abs(u)) < UNIT and np.max(abs(A).sum(axis=1)) < 8192
    v = A @ u
    h = Q("1.3597")
    assert Q(squares(v), 16 * (256 * UNIT) ** 2) < (h * Q(".0862")) ** 2
    assert Q(int(max(abs(v))), UNIT * 256) < h * Q(".031")
    assert Q(int(max(abs(v[:-64]))), UNIT * 256) < h * Q(".019")
    y = np.array([Q(j, UNIT * 256) / h for j in v.tolist()]).reshape(-1, 16)
    m = np.array([Q(k, 64) / h for k in noise.tolist()] + [Q(1, 4) / h] * 4)[:, None]
    z = y - m
    E4 = (-h4 / h**4 + ((y**4).sum() - (z**4).sum()) / 4) / 24
    lam = Q(".00484")
    # Centering in each path family eliminates all terms involving a constant row.
    c = (y**3 - z**3) / 24
    extra = np.zeros(A.shape[1], dtype=object)
    mat = A.tocoo()
    for i, j, k in zip(mat.row.tolist(), mat.col.tolist(), mat.data.tolist()):
        extra[j] += k * c.flat[i] / 256
    extra[len(jj) :] += (z**3).sum(axis=1)[:-4] / 48
    fine = np.array([Q(k, UNIT) / h for k in w.tolist()])
    start = np.r_[-(fine**3) / 6 + lam * fine, lam * 2 * m[:-4, 0]]
    norm2 = h6 / (36 * h**6) - lam * h4 / (3 * h**4) + lam**2 * (h2 + Q(3, 16)) / h**2
    norm2 += (extra * (extra + 2 * start)).sum() + (
        ((z**3).sum(axis=1)[-4:] / 48 + lam * 2 * m[-4:, 0]) ** 2
    ).sum()
    assert -Q(".000891") < E4 < -Q(".000889")
    assert norm2 < Q(".00411") ** 2
    return {
        "shape": list(A.shape),
        "gram_bounds": list(map(str, [joint, early, late])),
        "cross_peak": str(local),
        "quartic": str(E4),
        "gradient_sq": str(norm2),
    }


def coefficients():
    """Taylor bounds along the segment from the test vector to the minimizer."""
    lo, hi = Q("1.3595"), Q("1.3597")
    eps = Q(".0096")
    assert Q(".0128") / lo + (hi - lo) / lo < eps
    assert Q(".415") / hi + eps < Q(".315")
    assert Q(".037") / hi + eps < Q(".037")
    assert Q(".0862") + eps * Q("1.36") < Q(".1")
    assert Q(".031") + eps * Q("2.09") < Q(".052")
    assert Q(".019") + eps * Q("2.09") < Q(".040")
    assert Q(1, 4) / lo < Q(".184")
    assert Q(".1") ** 2 + Q(19, 64) / lo**2 < Q(".414") ** 2
    # Strip differences. Each norm takes the mean per oriented edge.
    assert Q("1.36") ** 2 + Q(1, 4) < Q("1.45") ** 2
    assert Q("2.09") ** 2 + Q(1, 4) < Q("2.15") ** 2
    assert Q("1.36") ** 2 * 2 < Q("1.93") ** 2 and Q(".1") ** 2 * 2 < Q(".142") ** 2
    rows = [
        (".315", ".037", 1, 1),
        (".414", ".236", "1.45", "2.15"),
        (".142", ".104", "1.93", "4.18"),
    ]

    def bound(row, d):
        b, c, g, h = map(Q, row)
        out = []
        for j in range(4):
            ratio = prod(sorted([b / c] * (d - j) + [g / h] * j)[:2])
            out.append(comb(d, j) * ratio * c ** (d - j) * h**j / factorial(d))
        return out

    root = {}
    variation = {}
    for k in range(1, 6):
        f, z, y = [bound(row, 2 * k) for row in rows]
        products = [times(root[j], root[k - j], 3) for j in range(1, k)]
        root[k] = [(b + sum(p[i] for p in products)) / 2 for i, b in enumerate(y)]
        variation[k] = [x + 4 * (a + b) for x, a, b in zip(f, z, root[k])]
    # The quartic Hessian is a difference of nonnegative forms.
    H = Q(".16")
    assert (
        Q(".037") ** 2 / 2
        + 2 * (Q(".063") ** 2 * Q("1.30") ** 2 + Q(".236") ** 2 * Q("1.13") ** 2)
        < H
    )
    assert 2 * Q(".052") ** 2 * Q("1.36") ** 2 < H
    grad = Q(".00411")
    shift = Q(".00484")
    v = grad + (H + shift) * eps
    u = variation[3][1] + H * v
    r = eps * (grad + shift * Q(".86")) + H * eps**2 / 2
    assert Q(".86") ** 2 > 1 / lo and Q(".86") ** 2 > Q("1.3598") / hi**2
    D = variation
    b8 = D[4][0] + D[3][1] * v + H * v**2 / 2
    b10 = D[5][0] + D[4][1] * v + D[3][2] * v**2 + D[2][3] * v**3 + u**2 / 2
    y = [Q(0), Q(2), Q(1, 3), Q(4, 45), Q(1, 35), Q(16, 1575)]
    lower = [x / (2 * hi) for x in y]
    upper = [x / (2 * lo) for x in y]
    rates = [
        (-Q(".000891") - r, -Q(".000889") + r),
        (-D[3][0] - v**2 / 2, D[3][0]),
        (-b8, b8),
        (-b10, b10),
    ]
    p = y
    for a, b in rates:
        p = times(p, y, 5)
        lower = [t + a * x for t, x in zip(lower, p)]
        upper = [t + b * x for t, x in zip(upper, p)]

    assert v < Q(".0057") and u < Q(".00101") and r < Q(".000087")
    for a, b, y, z in zip(
        lower[1:],
        upper[1:],
        [".73545", ".11866", ".03122", ".00992", ".00347"],
        [".73557", ".11939", ".03165", ".01020", ".003665"],
    ):
        assert Q(y) < a < b < Q(z)
    assert 5 * (hi - 1) / lo**2 < 1
    assert Q(".161") ** 8 < Q(1, 2000000)
    assert (lower[5] - Q(".00396") / 2000000) / Q(".00396") > Q(7, 8)
    assert upper[5] / Q(".00382") < Q(24, 25)
    return {
        "lower": list(map(str, lower[1:])),
        "upper": list(map(str, upper[1:])),
        "angular_intervals": [list(map(str, row)) for row in rates],
    }


def two_face_trial():
    """Whole-angle trial for a second face with any prior activation."""
    # theta^2 majorant on 0 <= y <= 2 from the positive inverse cosine series.
    Z = [Q(0), Q(2), Q(1, 3), Q(4, 45), Q(1, 35), Q(".105251")] + [Q(0)] * 5
    assert Q("3.141593") ** 2 < sum(a * 2**i for i, a in enumerate(Z)) < 10
    # The first quartic through degree four on a curvature y<=.02.
    y = Q(".02")
    assert Q(10, 512) < y
    assert Q(".811") + Q(".14") * y + Q(".04") * y**2 + Q(".012") * y**3 < Q(".82")
    x = Q(29, 128)
    assert (Q(3, 2) + Q(".82") * Q(25, 16)) / 64 + 8 * x**2 < Q(".4542")
    assert 16 * x**4 / 24 - 160 * x**6 / 720 > Q(".00172")
    P = list(map(Q, [0, ".73545", ".11866", ".03122", ".00992"])) + [Q(0)] * 6
    diff = [
        p - Q(".54") * (Q(".4542") * u - Q(".00172") * v)
        for p, u, v in zip(P, Z, times(Z, Z, 10))
    ]
    bs = [
        sum(Q(comb(k, i), comb(9, i)) * diff[i + 1] * 2**i for i in range(k + 1))
        for k in range(10)
    ]
    assert min(bs) > Q(".011")
    return str(min(bs))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    base, sums = compact()
    result = {
        "projection_lower": str(sums[0]),
        "residual_sq": str(sums[1]),
        "planes": {str(p): check(p, base, sums) for p in pairs},
        "series": coefficients(),
        "two_face_clearance": two_face_trial(),
    }
    if args.output:
        args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("Two-scale coefficient and transfer checks passed in all six planes.")


if __name__ == "__main__":
    main()
