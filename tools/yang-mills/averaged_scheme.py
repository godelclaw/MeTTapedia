"""Finite change of scheme for the fourth derivative of the Wilson log density.

This tests the momentum integral at one loop, using the ordered 16-path
transition, the inverse constant backgrounds and the normalized Haar noise.
Scrambled Sobol points estimate a numerical integral. The sample spread
across independent scramblings is not a rigorous error bound.

Example: python3 averaged_scheme.py --depth 1 --power 10 --repeats 4
"""

import argparse
from itertools import product
from math import log, pi

import numpy as np
from scipy.stats import qmc

from averaged_period import cross, link_stencil, multiply, quartic_trace, rotation


CORNERS = np.array(list(product(range(2), repeat=4)))
ORIGIN = np.zeros(4, dtype=int)
STEPS = np.eye(4, dtype=int)
SIGN = np.array([1, -1, -1, -1])


def dual(a):
    return a.conj().swapaxes(-1, -2)


def mean(links, tangent=False):
    """Imaginary variation of each word in the outgoing left frame."""
    weights = np.zeros_like(links)
    rows = {}
    paths = []
    for eps in CORNERS:
        c = np.eye(4)[0]
        stem = []
        z = ORIGIN
        for i in np.flatnonzero(eps):
            stem.append((i, z, rotation(c)))
            c = multiply(c, links[i])
            z = z + STEPS[i]
        for i, u in enumerate(links):
            w = multiply(multiply(multiply(c, u), u), SIGN*c)
            weights[i] += w/16
            if tangent:
                entries = stem + [(i, eps, rotation(c)),
                                  (i, eps+STEPS[i], rotation(multiply(c, u)))]
                entries += [(k, pos+2*STEPS[i], -rotation(w)@s)
                            for k, pos, s in stem]
                paths.append((i, w, entries))
    length = np.sqrt((weights*weights).sum(axis=1))
    out = weights/length[:, None]
    for i, w, entries in paths:
        h = multiply(w, out[i]*SIGN)
        left = (h[0]*np.eye(3)-cross(h[1:]))/(16*length[i])
        for k, pos, s in entries:
            key = tuple(pos)
            if key not in rows:
                rows[key] = np.zeros((12, 12), dtype=links.dtype)
            rows[key][3*i:3*i+3, 3*k:3*k+3] += left@s
    return out, length, rows


def preimage(out):
    """Each update gains at least one Taylor order at zero."""
    v = out[:, 1:]/2
    for _ in range(7):
        u = np.column_stack((np.sqrt(1-(v*v).sum(axis=1)), v))
        v = v + (out[:, 1:]-mean(u)[0][:, 1:])/2
    return u


def coefficients(samples, grid):
    # Extract the first five coefficients on a small complex circle.
    c = np.array([np.tensordot(grid**(-k)/len(grid), samples, axes=(0, 0))
                  for k in range(5)])
    assert abs(c.imag).max() < 3e-8
    return c.real


def pack(values, grid):
    offsets = list(values[0])
    c = coefficients(np.array([[row[z] for z in offsets] for row in values]), grid)
    return np.array(offsets), c.transpose(1, 0, 2, 3).reshape(len(offsets), -1)


def symbol(p, packed, d):
    offsets, a = packed
    return (np.exp(1j*p@offsets.T)@a).reshape(-1, 5, d, d).transpose(1, 0, 2, 3)


def multiply_jet(a, b):
    return np.stack([sum(a[j]@b[k-j] for j in range(k+1))
                     for k in range(5)])


def inverse_jet(a):
    inv = [np.linalg.inv(a[0])]
    for k in range(1, 5):
        inv.append(-inv[0]@sum(a[j]@inv[k-j] for j in range(1, k+1)))
    return np.stack(inv)


def logdet(a):
    """Fourth coefficient. All matrix products retain their order."""
    return quartic_trace(np.linalg.inv(a[0])@a[1:]).real


def rooted_check(p, links):
    """Check a single cell before Taylor extraction, including Haar lengths.

    At each nonzero momentum, compare the projected quadratic form with
    15 tree links removed against the Gaussian integral in gauge and
    transverse coordinates. No fourth-order or infinite-volume limit is
    needed in this identity.
    """
    def matrix(rows, q):
        return sum(np.exp(1j*q@offset)*m for offset, m in rows.items())

    def ld(a):
        return np.linalg.slogdet(a)[1]

    out, length, move = mean(links, True)
    q = p/2 + pi*CORNERS
    aliases = np.kron(np.exp(-1j*q@CORNERS.T)/4, np.eye(12))
    keep = [bool(x[i:].any()) for x in CORNERS for i in range(4)]
    tree = aliases[:, np.repeat(keep, 3)]
    assert tree.shape == (192, 147)
    a = np.zeros((192, 192), dtype=complex)
    t = np.hstack([matrix(move, z) for z in q])/4
    precision = np.diag(np.repeat(4*length, 3))
    c = np.linalg.inv(precision).astype(complex)
    alternate = 0.
    bare = link_stencil(links)
    for k, z in enumerate(q):
        block = slice(12*k, 12*k+12)
        h = matrix(bare, z)
        d = h[:12, 12:]
        g = dual(d)@d
        proj = np.eye(12)-d@np.linalg.solve(g, dual(d))
        a[block, block] = proj@h[:12, :12]@proj
        c += t[:, block]@np.linalg.inv(h)[:12, :12]@dual(t[:, block])
        alternate += ld(h)/2-ld(g)
    d = matrix(link_stencil(out), p)[:12, 12:]
    alternate += ld(np.block([[c, d], [dual(d), np.zeros((3, 3))]]))/2
    rooted = dual(tree)@(a+dual(t)@precision@t)@tree
    assert np.linalg.eigvalsh(rooted)[0] > 0
    return ld(rooted)/2 - ld(precision)/2 - alternate


class Scheme:
    def __init__(self, weights, depth, radius=.04, count=20):
        self.depth = depth
        grid = radius*np.exp(2j*pi*np.arange(count)/count)
        angle = grid[:, None]*np.array(weights)
        fields = np.concatenate((np.cos(angle)[:, :, None],
                                 np.sin(angle)[:, :, None]*np.eye(4, 3)), axis=-1)
        self.bare = []
        self.moves = []
        self.noise = []
        for j in range(depth+1):
            self.bare.append(pack([link_stencil(u) for u in fields], grid))
            if j < depth:
                fields = [preimage(u) for u in fields]
                data = [mean(u, True) for u in fields]
                self.moves.append(pack([rows for _, _, rows in data], grid))
                self.noise.append(coefficients(
                    [np.diag(np.repeat(.25/l, 3)) for _, l, _ in data], grid))

    def levels(self, p):
        """Keep all aliases contiguous within each parent."""
        yield p
        for _ in range(self.depth):
            p = (p[:, None, :]/2+pi*CORNERS).reshape(-1, 4)
            p = (p+pi) % (2*pi)-pi
            yield p

    def propagate(self, c, step):
        t = symbol(step[0], self.moves[step[1]], 12)/4
        cov = multiply_jet(multiply_jet(t, c), dual(t))
        return cov.reshape(5, -1, 16, 12, 12).sum(axis=2) + self.noise[step[1]][:, None]

    def value(self, p, check=False):
        levels = list(self.levels(p))
        top = symbol(p, self.bare[0], 15)
        dtop = top[:, :, :12, 12:]
        base = inverse_jet(top)[:, :, :12, :12]
        c = inverse_jet(symbol(levels[-1], self.bare[-1], 15))[:, :, :12, :12]
        for j in reversed(range(self.depth)):
            if check:
                t = symbol(levels[j+1], self.moves[j], 12)
                d = symbol(levels[j+1], self.bare[j+1], 15)[:, :, :12, 12:]
                out = symbol(levels[j], self.bare[j], 15)[:, :, :12, 12:]
                diff = multiply_jet(t, d)-out.repeat(16, axis=1)
                assert abs(diff).max() < 3e-8, abs(diff).max()
            c = self.propagate(c, (levels[j+1], j))

        def restricted(v):
            # The saddle determinant equals the transverse determinant
            # times a common signed gauge determinant.
            a = np.zeros_like(top)
            a[:, :, :12, :12] = v
            a[:, :, :12, 12:] = dtop
            a[:, :, 12:, :12] = dual(dtop)
            return logdet(a)

        return restricted(c)-restricted(base)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--power", type=int, default=8)
    parser.add_argument("--depth", type=int, default=1)
    parser.add_argument("--repeats", type=int, default=4)
    args = parser.parse_args()
    ab = [1, 1, 0, 0]
    rays = (ab, [1, 0, 0, 0], [0, 1, 0, 0])
    schemes = [Scheme(w, args.depth) for w in rays]
    batch = max(1, 1024//(16**args.depth))
    rng = np.random.default_rng(42)
    test = rng.uniform(-pi, pi, (min(batch, 5), 4))
    check = []
    for p in rng.uniform(-pi, pi, (8, 4)):
        v = rng.normal(0, .03, (4, 3))
        u = np.column_stack((np.sqrt(1-(v*v).sum(axis=1)), v))
        check.append(rooted_check(p, u))
    print("rooted determinant difference", max(map(abs, check)), flush=True)
    assert max(map(abs, check)) < 1e-9
    a = schemes[0].value(test, True)
    b = Scheme(ab, args.depth, .06, 28).value(test)
    print("depth", args.depth, "circle difference", abs(a-b).max(), flush=True)
    assert np.allclose(a, b, atol=1e-6)
    estimates = []
    for k in range(args.repeats):
        pts = qmc.Sobol(5, scramble=True, seed=5117+k).random_base2(args.power)
        radius = np.sqrt(pts[:, 1])
        sites = np.column_stack((np.ones(len(pts)), 2*pts[:, 2:]-1))
        for d in range(4):
            pick = (4*pts[:, 0]).astype(int) == d
            sites[pick] = np.roll(sites[pick], d, axis=1)
        sites *= (pi*radius)[:, None]
        accum = []
        for i in range(0, len(pts), batch):
            part = sites[i:i+batch]
            x, y, z = [obj.value(part) for obj in schemes]
            accum.extend((x-y-z)/4)
        estimates.append(np.mean(2*radius**2*accum))
        print("sample", k, estimates[-1], flush=True)
    delta = np.mean(estimates)
    print("delta", delta, "replicate spread", np.std(estimates))
    print("predicted change from bare", -11*log(2)*args.depth/(3*pi*pi)+delta)
