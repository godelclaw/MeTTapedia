"""Finite tests for the physical pin comparison in Appendix R.

Run python3 averaged_physical.py next to averaged_connected.py.
The power tests and cumulants use fractions. The periodic Picard test,
ordered group products, determinant and quadrature checks are numerical
diagnostics. They do not sample the full Wilson integral.
"""

from fractions import Fraction as Q
from itertools import product
from math import factorial

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.fft import fftn, ifftn

from averaged_connected import ct, curl, flux16t

if not __debug__:
    raise RuntimeError("Enable assertions for the comparisons.")


def log_coefficients(a):
    # A' = A (log A)' with A(0) = 1.
    z = [Q(0)]
    for k in range(1, len(a)):
        z.append(a[k] - sum((i * z[i] * a[k-i] for i in range(1, k)), Q(0)) / k)
    return z


def exact():
    series = [Q(4**k * factorial(k), (k+1) * factorial(2*k+1)) for k in range(6)]
    coeff = log_coefficients(series)
    assert -coeff[5] == Q(13, 467775)
    one_variance = [Q(1, 3**k * factorial(k)) for k in range(6)]
    assert log_coefficients(one_variance)[5] == 0
    print("negative log, fifth", -coeff[5], "single variance", 0)
    for n in (6, 12):
        nodes, weights = leggauss(n)
        u = (nodes + 1) / 2
        v = (1-u[:, None]**2) * u
        a = [float(weights @ v**k @ weights) / (4*factorial(k)) for k in range(6)]
        err = abs(float(log_coefficients(a)[5]) - float(coeff[5]))
        assert err < 2e-16
        print("quadrature", n, "absolute error", err)
    gamma = Q(39, 20)
    assert 8*Q(12, 5)-10*gamma == -Q(3, 10)
    assert 8*gamma-7*Q(9, 4) == -Q(3, 20)
    for eta in [Q(1, 40), Q(1, 32), Q(1, 25), Q(1, 16)]:
        price = 4*Q(24, 5) + 20*eta - 20
        corrected = 3*Q(24, 5) + 20*eta - 16
        assert corrected <= -Q(7, 20)
        print("depth", eta, "fixed disk load", gamma+2*eta-2,
              "period exponent", price, "after correction", corrected)


def words():
    """Letters (direction, offset, sign) for all ordered connectors."""
    for eps in product(range(2), repeat=4):
        off = np.zeros(4, dtype=int)
        start = []
        for i, bit in enumerate(eps):
            if bit:
                start.append((i, off.copy(), 1))
                off[i] += 1
        for mu, unit in enumerate(np.eye(4, dtype=int)):
            yield start + [(mu, off, 1), (mu, off+unit, 1)] + [
                (i, a+2*unit, -1) for i, a, _ in reversed(start)]


def path_indices(n):
    x = 2*np.indices((n//2,)*4)
    indices, signs = [], []
    for path in words():
        for mu, off, sign in path:
            indices.append(mu*n**4 + np.ravel_multi_index(
                tuple((x[i]+off[i]) % n for i in range(4)), (n,)*4))
            signs.append(sign)
    return np.array(indices), np.array(signs)[:, None, None, None, None]


def forward(a, table):
    i, s = table
    return np.add.reduceat(a.ravel()[i]*s, starts).reshape((16, 4)+i.shape[1:])


def reverse(b, table):
    i, s = table
    n = 2*i.shape[1]
    result = np.zeros((4,)+(n,)*4)
    np.add.at(result.ravel(), i, s*b.reshape((64,)+i.shape[1:])[owners])
    return result


sizes = [len(w) for w in words()]
starts = np.cumsum([0]+sizes[:-1])
owners = np.repeat(np.arange(64), sizes)


def picard():
    # Keep all links at both scales on a side-12 periodic torus.
    tables = [path_indices(n) for n in (12, 6)]
    axes = tuple(range(1, 5))
    lap = sum(4*np.sin(np.pi*x/12)**2 for x in np.indices((12,)*4))
    lap.flat[0] = 1

    def green(a):
        u = fftn(a, axes=axes)
        u[:, 0, 0, 0, 0] = 0
        return ifftn(u/lap, axes=axes).real

    def pair(v, w):
        return np.vdot(curl(v[0]), curl(w[0])) + 4*sum(
            np.vdot(a, b) for a, b in zip(v[1:], w[1:]))

    p = np.zeros((6,)+(3,)*4)
    p.flat[0] = 1
    noise = []
    for _ in tables:
        noise.append(ct(p)/4)
        p = flux16t(p)/16
    normal = [green(ct(p)), *reversed(noise)]
    nu = pair(normal, normal)
    tangent = [a/nu for a in normal]

    def project(v):
        value = pair(v, normal)
        return [a-value*b for a, b in zip(v, tangent)]

    def evaluate(v):
        a = v[0]
        f = curl(a)
        value = 2*np.sum(np.sin(f/2)**2)
        stack = []
        for table, m in zip(tables, v[1:]):
            angles = forward(a, table)
            mean = angles.mean(axis=0)
            y = angles-mean
            phase = np.angle(np.exp(1j*y).mean(axis=0))
            value += 8*np.sum(np.sin((y-m)/2)**2 - np.sin((y-phase)/2)**2)/16
            stack.append((y, phase, m, table))
            a = mean+m
        pin = curl(a).flat[0]
        # Reverse derivative after subtracting the quadratic gradient.
        b = np.zeros_like(a)
        grad_m = []
        for y, phase, m, table in reversed(stack):
            t = np.sin(y-m)
            grad_m.append(b/4-t.mean(axis=0)-m)
            dy = t-np.sin(y-phase)
            b = reverse((b+4*(dy-dy.mean(axis=0)))/16, table)
        return value, pin, [green(b+ct(np.sin(f)-f)), *reversed(grad_m)]

    rng = np.random.default_rng(550)
    a = rng.normal(size=tangent[0].shape)
    b = rng.normal(size=forward(a, tables[0]).shape)
    adj = abs(np.vdot(forward(a, tables[0]), b)-np.vdot(a, reverse(b, tables[0])))
    assert adj < 2e-10
    v = [0.018*rng.normal(size=x.shape) for x in tangent]
    _, _, grad = evaluate(v)
    def shift(h):
        return evaluate([x+h*u for x, u in zip(v, tangent)])[0]
    diff = (shift(1e-4)-shift(-1e-4))/2e-4
    defect = abs(diff-pair(v, tangent)-pair(grad, tangent))
    assert defect < 3e-9
    print("periodic variance", nu, "adjoint", adj, "gradient error", defect)
    rows = []
    for angle in (2., 1.5, 1., .75):
        v = [angle*u for u in tangent]
        forces = []
        for _ in range(5):
            _, pin, grad = evaluate(v)
            assert abs(pin-angle) < 3e-14
            new = [angle*u-a for u, a in zip(tangent, project(grad))]
            step = [a-b for a, b in zip(v, new)]
            forces.append(float(np.sqrt(pair(step, step))))
            v = new
        rows.append(forces)
        print("angle", angle, "forces", " ".join("%.6g" % f for f in forces))
    orders = np.log(np.array(rows[0])/rows[2])/np.log(2)
    assert np.max(abs(orders-[3, 5, 7, 9, 11])) < .4
    print("orders from angles 2 and 1", orders)


def unit(v):
    x = np.linalg.norm(v, axis=-1, keepdims=True)
    return np.concatenate([np.cos(x), np.sinc(x/np.pi)*v], axis=-1)


def inv(q):
    return q*np.array([1., -1., -1., -1.])


def mul(p, q):
    a, b = p[..., :1], p[..., 1:]
    c, d = q[..., :1], q[..., 1:]
    return np.concatenate([a*c-np.sum(b*d, axis=-1, keepdims=True),
                           a*d+c*b+np.cross(b, d)], axis=-1)


def background(n, t):
    """First exact unit mean in endpoint frames, then linear tile pullback.
    The site grid is open. The observed coarse side in fine units is 2n.
    """
    base = t*np.array([[1., 0, 0], [0, 1, 0], [.45, -.3, 0], [0, 0, -.2]])
    coords = np.indices((2*n+1, 2*n+1, n, n))
    frame = np.array([1., 0., 0., 0.])
    for a, x in zip(base, coords):
        frame = mul(frame, unit(2*x[..., None]*a))
    exact = []
    for path in words():
        q = np.array([1., 0., 0., 0.])
        for i, _, sign in path:
            q = mul(q, unit(sign*base[i]))
        exact.append(q)
    means = np.mean(np.reshape(exact, (16, 4, 4)), axis=0)
    means /= np.linalg.norm(means, axis=1, keepdims=True)
    components = []
    for mu in (0, 1):
        m = mul(mul(frame, means[mu]), inv(np.roll(frame, -1, mu)))
        length = np.linalg.norm(m[..., 1:], axis=-1)
        theta = np.arctan2(length, m[..., 0])
        components.append(m[..., 3]/np.sinc(theta/np.pi))
    a, b = components
    f = (a+np.roll(b, -1, 0)-np.roll(a, -1, 1)-b)[:2*n-1, :2*n-1]
    tent = np.convolve(np.ones(n), np.ones(n))
    flux = tent @ f.sum(axis=(2, 3)) @ tent / n**4
    return flux/((2*n)**2 * 2*t**2)


def determinant():
    rng = np.random.default_rng(413)
    err = 0.
    for _ in range(50):
        r = rng.uniform(.25, 1)
        e = rng.normal(size=(2, 3))
        e *= r*rng.uniform(.1, .95)/np.linalg.norm(e, 2)
        jac = np.block([[r*np.eye(2), -e], [-e.T, r*np.eye(3)]])
        ratio = np.linalg.det(jac)/(r**5*np.linalg.det(np.eye(2)-e@e.T/r**2))
        err = max(err, abs(1-ratio))
    assert err < 2e-14
    print("relative Jacobian error", err)
    # Charged commuting symbols, with the zero block removed.
    for side in (8, 16, 32, 48):
        grids = np.ogrid[tuple(slice(side) for _ in range(4))]
        def shift(v):
            a = sum(4*np.sin((np.pi*x+y)/side)**2 for x, y in zip(grids, v))
            a.flat[0] = 1.
            return a
        symbol = shift(np.zeros(4))
        v = np.array([.7, -.5, .2, .4])
        print("side", side, "shifted log sum",
              np.sum(np.log(shift(v)/symbol)), np.sum(np.log(shift(v/2)/symbol)))


if __name__ == "__main__":
    exact()
    picard()
    for n in (2, 4, 8):
        ratios = [background(n, h/(2*n)) for h in (.1, .01, .001)]
        print("block length", 2*n, "area ratios", ratios)
        assert abs(1-ratios[-1]) < 2e-5
    determinant()
