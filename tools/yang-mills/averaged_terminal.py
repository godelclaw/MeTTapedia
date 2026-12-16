"""Three-level terminal response for the averaged Wilson history.

Run python3 averaged_terminal.py --output averaged_terminal_results.json
next to averaged_connected.py. The solve suggests a compact dyadic field.
The certificate uses only the integer field, including the cut boundary.
"""

import argparse
import json
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path

import numpy as np
from scipy.fft import ifftn, irfftn, rfftn

from averaged_connected import (
    block16,
    curl,
    dc,
    even,
    fix,
    grad,
    maxabs,
    paths,
    squares,
    trans16,
    treemask,
)

if not __debug__:
    raise RuntimeError("Enable assertions to run the certificates.")


def propose(n):
    """Fold the diagonal link propagators through three noisy averages."""
    s = (n,) * 4
    d = np.expm1(2j * np.pi * np.indices(s) / n)
    p = 2 - 2 * np.cos(2 * np.pi * np.arange(8 * n) / (8 * n))
    L = sum(p.reshape((1,) * i + (-1,) + (1,) * (3 - i)) for i in range(4))
    L.flat[0] = np.inf
    v = 1 / L
    L = L[:, :, :, : 4 * n + 1].copy()
    for _ in range(3):
        m = v.shape[0]
        u = 2 + 2 * np.cos(2 * np.pi * np.arange(m) / m)
        v *= u[:, None, None, None]
        for j in range(4):
            v *= u.reshape((1,) * j + (-1,) + (1,) * (3 - j))
            a, b = np.split(v, 2, axis=j)
            v = a + b
        v = v / 4096 + 0.25
    wh = np.stack([1 / v.swapaxes(0, j) for j in range(4)])
    den = (abs(d) ** 2 * wh).sum(axis=0)
    den.flat[0] = 1.0
    phi = -wh[0] * d[0].conj() / den
    lam = wh * (1.0 * (np.arange(4) == 0)[:, None, None, None, None] + d * phi)
    lam[:, 0, 0, 0, 0] = 0
    dual = np.stack([ifftn(x).real for x in lam])
    a = []
    b = []
    for j in range(4):
        v = dual[j]
        for _ in range(3):
            y = np.zeros((2 * len(v),) * 4)
            y[::2, ::2, ::2, ::2] = v
            for i in range(4):
                y += np.roll(y, 1, i)
            y += np.roll(y, 1, j)
            v = y
        u = rfftn(v, overwrite_x=True)
        del v, y
        u /= L
        v = irfftn(u, overwrite_x=True)
        del u
        v /= 4096
        if j == 0:
            v += 1 / (8 * n**4)
        a.append(v)
        w = v + np.roll(v, -1, j)
        for i in range(4):
            h = np.moveaxis(w, i, 0)
            w = np.moveaxis(h[::2] + h[1::2], 0, i)
        b.append(w / 16)
        del h, w
    del L
    b = np.stack(b) + trans16(trans16(dual)) / 1024
    c = block16(b) / 16 + trans16(dual) / 64
    cc, pc = fix(c, ifftn(phi).real)
    bb, pb = fix(b, -pc)
    p = paths(a)
    z = sum(p[even(e)] for e in product(range(2), repeat=4)) / 16 + pb
    for e in product(range(2), repeat=4):
        v = p[even(e)]
        v[:] = z - v
    for j in range(4):
        a[j] += grad(p, j)
    return a, bb, cc


def certificate():
    n = 13
    a, b, c = propose(n)
    q = 2**40

    def make(x):
        k = x.shape[0] // n
        assert np.isfinite(x).all() and np.max(np.abs(x)) < 0.9
        y = np.roll(np.rint(q * x).astype(np.int64), k * (n // 2), axis=(0, 1, 2, 3))
        assert maxabs(y) <= q
        return y

    for j in range(4):
        a[j] = make(a[j])
    b = np.stack([np.pad(make(x), 4) for x in b])
    c = np.stack([np.pad(make(x), 2) for x in c])
    e = np.zeros((4,) + (n + 2,) * 4, dtype=np.int64)
    e[(0,) + (n // 2 + 1,) * 4] = q

    def checktree(x):
        y = x.copy()
        treemask(y)
        assert np.array_equal(x, y)

    checktree(b)
    checktree(c)

    # A slab covers one terminal cell along axis zero with a two-link
    # halo on each side. The three transverse axes have full cell padding.
    def slab(i):
        z = np.zeros((4, 12, 8 * (n + 2), 8 * (n + 2), 8 * (n + 2)), dtype=np.int64)
        start = 8 * i - 2
        l = max(start, 0)
        h = min(start + 12, 8 * n)
        for k in range(4):
            z[k, l - start : h - start, 8:-8, 8:-8, 8:-8] = a[k][l:h]
        return z

    m = b * 16
    for i in range(-1, n + 1):
        z = slab(i)
        checktree(z)
        m[:, 4 * i + 4 : 4 * i + 8] -= block16(z)[:, 1:5]
        del z
    w = c * 16 - block16(b)
    v = e * 16 - block16(c)
    s = m * 16 - trans16(w)
    u = w * 16 - trans16(v)
    treemask(s)
    treemask(u)
    nn = [squares(s), squares(u)]
    rr = 0
    for i in range(-1, n + 1):
        z = slab(i)
        r = dc(z)
        r *= 64
        r -= trans16(m[:, np.arange(4 * i + 3, 4 * i + 9) % (4 * (n + 2))])
        treemask(r)
        rr += squares(r[:, 2:10])
        del z, r
    bounds = [Q(125, 10**7), Q(65, 10**9), Q(16, 10**8)]
    residual = [rr] + nn
    for x, y in zip(residual, bounds):
        assert Q(x, (64 * q) ** 2) < y * y
    error = 3 * sum(x * y for x, y in zip([1100, 350, 92], bounds))
    assert error < Q(".042")
    f = curl(c)
    fourth = sum(int(x) ** 4 for x in f.ravel())
    center = 2 * (n // 2 + 1)
    probe = int(f[0, center + 1, center + 1, center, center])
    assert Q(probe, q) > Q(".161")
    assert Q(".161") < Q(maxabs(f), q) < Q(".162")
    assert Q(fourth, q**4) < Q(".367") ** 4
    assert Q(".367") + error + Q(".000001") < Q(".410")
    assert Q(".162") + error < Q(".205")
    # The fourth derivative of the positive radial Gaussian polynomial.
    heat = (
        sum(
            x
            * Q("1.36") ** j
            * prod(range(7 - 2 * j, 11 - 2 * j))
            * Q(".41") ** (6 - 2 * j)
            for j, x in enumerate([1, 55, 990, 6930])
        )
        / 32
    )
    assert heat < 16650
    price = 32 * 16650 * Q(".41") ** 4
    assert price < Q(1105920, 64)
    assert price * Q(".00396") / 2000000 < Q(1105920, 10**8) * Q(".00382")
    return {
        "period": n,
        "unit": q,
        "residual_scale": 64 * q,
        "residual_squares": residual,
        "trial_max": maxabs(f),
        "trial_probe": probe,
        "trial_fourth": fourth,
        "curl_error_bound": str(error),
        "fourth_derivative": str(heat),
        "thermal_bound": str(price),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    dst = parser.parse_args().output
    result = certificate()
    if dst:
        dst.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print("Three-level terminal checks passed.")
