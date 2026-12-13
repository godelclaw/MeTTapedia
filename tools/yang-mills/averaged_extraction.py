"""Full plaquette marginal at leading order and disk jets of the SU(2) history.

The disk reads four fine plaquettes and the empty-connector path of each
boundary link. Remaining interactions and all Haar normalizers belong to
a separate exact ratio. These jets measure the disk term alone.

Python 3 with python-flint. The --trial option also uses NumPy, SciPy and
autograd. Set OPENBLAS_NUM_THREADS=1 for the floating point trial.
"""
import hashlib
import json
from fractions import Fraction
from math import comb, factorial
from pathlib import Path

from flint import arb, ctx


def quotients(t, n):
    # q_j = I_{j+1}(t)/I_j(t). Positivity and the Bessel recurrence
    # enclose the starting value in [0,t/(2*(j+1))].
    j = n + 96
    u = t / (2 * (j + 1))
    q = arb(u / 2, u / 2)
    a = []
    for k in range(j - 1, 0, -1):
        q = 1 / (2 * (k + 1) / t + q)
        if k <= n:
            a.append(q)
    return a[::-1]


def minus_log(a):
    # -d log A = -dA/A in the polynomial ring modulo y^5.
    b = [0]
    for k in range(1, len(a)):
        b.append(-(a[k] + sum((j * b[j] * a[k-j] for j in range(1, k)), 0*a[0]) / k) / a[0])
    return b[1:]


def jets(beta, bits, extra):
    ctx.prec = bits
    t = arb(str(beta))
    n = 96 + int(beta) // 2 + extra
    # c_j = I_{j+1}(t)/I_1(t), and likewise at t/4.
    terms = [arb(1)] + [arb(0)] * 5
    coeff = arb(1)
    for j, (u, v) in enumerate(zip(quotients(t, n), quotients(t/4, n)), 1):
        coeff *= (u * v)**4
        for k in range(6):
            # [y^k] U_j(1-y) = (-2)^k binom(j+k+1, 2k+1).
            last = (j+1) * coeff * (-2)**k * comb(j+k+1, 2*k+1)
            terms[k] += last
            if j == n:
                # The quotient at t is < 1 (positive integral for I_j,
                # followed by integration by parts). At t/4 use the
                # recurrence. For j>=n both combinatorial ratios are <2.
                assert t / (8 * (n + 2)) < arb(1) / 4
                assert n + k + 2 < 2 * (n-k+1)
                # Subsequent ratios < 4/256. Widen by 1/63.
                terms[k] += arb(0, abs(last)/63)
    assert terms[0] > 0
    return minus_log(terms)


def plaquette_marginal():
    """Enumerate the two-face term of the *full* first plaquette marginal.

    In tree gauge, a path contributes its two middle edges after deleting
    the tree edges. Haar center signs require even multiplicities. For
    surviving words we check the full cyclic orders up to trace inversion.
    """
    from collections import Counter
    from itertools import product

    def shift(x, d, length=1):
        return tuple(v + length * (k == d) for k, v in enumerate(x))

    def inverse(word):
        return tuple((x, d, -sign) for x, d, sign in reversed(word))

    def edge(x, d):
        if x[d] % 2 == 0 and not any(v % 2 for v in x[d+1:]):
            return ()  # Increasing-coordinate connector tree.
        return ((x, d, 1),)

    def square(x, i, j):
        return (edge(x, i) + edge(shift(x, i), j)
                + inverse(edge(shift(x, j), i)) + inverse(edge(x, j)))

    def path(x, d, bits):
        y = tuple(i+b for i, b in zip(x, bits))
        return edge(y, d) + edge(shift(y, d), d)

    def support(word):
        edges = frozenset((x, d) for x, d, _ in word)
        assert len(edges) == len(word)  # No repeated link in one word.
        return edges

    def trace(word):
        return min(w[i:]+w[:i] for w in (word, inverse(word)) for i in range(len(w)))

    def fuse(q, r):
        shared, = support(q) & support(r)
        i = next(i for i, u in enumerate(q) if u[:2] == shared)
        j = next(j for j, u in enumerate(r) if u[:2] == shared)
        if q[i][2] == r[j][2]:
            return fuse(q, inverse(r))
        return q[i+1:]+q[:i]+r[j+1:]+r[:j]

    origin = (0, 0, 0, 0)
    sides = [(origin, 0), (shift(origin, 0, 2), 1),
             (shift(origin, 1, 2), 0), (origin, 1)]
    paths = [[path(x, d, b) for b in product(range(2), repeat=4)] for x, d in sides]
    words = {}
    for a, b, c, d in product(*paths):
        word = a + b + inverse(c) + inverse(d)
        words.setdefault(support(word), Counter())[word] += 1
    assert sum(sum(row.values()) for row in words.values()) == 16**4

    # Modulo two, one face must cross both seams of the output square.
    # The other either lies within a corner cell or crosses just one seam.
    counts = []
    for z, w in product(range(2), repeat=2):
        q = square((1, 1, z, w), 0, 1)
        assert support(q) not in words
        for y in product(range(4), range(4), range(2), range(2)):
            for i in range(4):
                for j in range(i+1, 4):
                    if y[i] % 2 and y[j] % 2:
                        continue
                    r = square(y, i, j)
                    matched = words.get(support(q) ^ support(r), {})
                    if matched:
                        for word in matched:
                            if len(r) == 1:
                                # Removing a single Haar edge leaves the first face.
                                assert not support(q) & support(r)
                                assert trace(q) == trace(tuple(u for u in word if u[:2] != r[0][:2]))
                            else:
                                assert trace(word) == trace(fuse(q, r))
                        counts.append([z, w, *y, i, j, sum(matched.values())])
    coefficient = Fraction(sum(row[-1] for row in counts), 16**4 * 4**2)
    assert coefficient == Fraction(3, 65536)
    assert 2**265 * Fraction(1, 2**384) < coefficient
    return dict(columns="z w y0 y1 y2 y3 mu nu multiplicity", matches=counts,
                moment="E Re(V_p) for the normalized first Wilson marginal",
                leading_beta6=str(coefficient))


def diagnostic():
    rows = []
    for b in [Fraction(1, 4), 1, 4, 16, 64, 256, 1024, 4096]:
        x = jets(b, 256, 0)
        y = jets(b, 384, 48)
        assert all(u.overlaps(v) for u, v in zip(x, y))
        assert all(not v.contains(0) for v in (y[1], y[4]))
        rows.append(dict(beta=str(b), coefficients=[str(v.str(18)) for v in y]))
    # Leading coefficient of y^k is this rational times beta^(8*k).
    leading = minus_log([Fraction((n+1)*(-1)**n, 2**(15*n)*factorial(n+1)**8)
                         for n in range(6)])
    assert all(leading)
    # Check constants for the deletion argument and both tails.
    D = 2**16
    assert Fraction(1, 2**26 - 1) <= Fraction(1, 4*D)
    assert 2**216 * Fraction(2**116, 2**384) == Fraction(1, 2**52)
    return dict(source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                full_marginal=plaquette_marginal(),
                quantity="coefficients y^1 through y^5 of negative log disk density, y=1-Re(g)",
                leading=[str(x) for x in leading], precision_bits=[256,384],
                cutoffs="floor(beta/2) + 96 and +144, geometric remainder included",
                scope="jets for disk alone, leading moment for full marginal", rows=rows)


def conditional_trial(samples=128):
    """Two genuine Haar eliminations at once, with a coupled Gaussian proposal.

    The output link is rotated symmetrically. Common random numbers and
    translations reduce variance. Each independent unit is a whole history.
    This diagnostic makes no inference from the effective sample size to
    control of rare events or to a bound on a spatial norm.
    """
    import numpy as np
    from scipy.special import ive
    import averaged_haar_importance as h

    beta, side, seed = 2**22, 3, 20261213
    rng = np.random.default_rng(seed)
    model = h.Tangent(side, 2, np.zeros(4), 4.)
    mul, inv = h.qmul, h.star

    def square(u, i, j):
        a, b = u[..., i, :], u[..., j, :]
        return mul(mul(a, np.roll(b, -1, axis=i)),
                   inv(mul(b, np.roll(a, -1, axis=j))))[(slice(None, None, 2),)*4]

    # Large beta floating point calculation, independent of the Arb table.
    # c_1 is the coefficient of y in -log Omega.
    n = np.arange(1., 8193.)
    w = n**2
    for t in (beta, beta/4):
        w *= (ive(n,t)/ive(1,t))**4
    w /= w.sum()
    c1 = np.dot(w, n**2-1)/3

    def tags(u):
        a, b = square(u, 0, 1), square(u, 2, 3)
        comm = mul(mul(a,b), inv(mul(b,a)))
        y = .5*((a-np.array([1.,0.,0.,0.]))**2).sum(axis=-1)
        z = .5*((comm-np.array([1.,0.,0.,0.]))**2).sum(axis=-1)
        angle = 2*np.arcsin(np.sqrt(y.ravel()/2))
        series = np.sinc(angle[:,None]*n/np.pi) @ w / np.sinc(angle/np.pi)
        disk = -np.log(series.reshape(y.shape)) - c1*y
        return np.stack([(beta*y)**5, (beta*y)**3*(beta**2*z), beta*disk], axis=-1)

    angles = np.arange(3)*.375/np.sqrt(beta)
    weights, pairs = [], []
    for _ in range(samples):
        draw, energy, _ = h.gaussian_draw(model, model, rng)
        v, fields, jac, inside = h.group_fields(side, np.zeros(4), draw[0], beta**(-.5))
        assert inside
        cost, _ = h.cost_of_fields(v, fields, beta, 4.)
        weights.append(jac + energy - cost)
        moment = tags(fields[0]).reshape(-1, 3)
        m = h.nonlin.quaternion_paths(fields[0],4)[...,0,:].reshape(-1,4)
        l = np.exp(-8*beta*m[:,0,None]*np.sin(angles/2)**2)
        l *= np.cosh(4*beta*m[:,1,None]*np.sin(angles))
        pairs.append(l.T @ np.column_stack((np.ones(len(m)),moment))/len(m))

    def estimate(a):
        e = a[:,:,1:] / a[:,:,:1]
        contrast = (e[:,2]-e[:,0])-4*np.cos(angles[1]/2)**2*(e[:,1]-e[:,0])
        return np.column_stack((e[:,0],contrast))

    def record(size):
        w0 = np.exp(np.array(weights[:size])-max(weights[:size]))
        a = w0[:,None,None]*np.array(pairs[:size])
        total = a.sum(axis=0,keepdims=True)
        theta = estimate(total)[0]
        jack = estimate(total-a)
        return dict(samples=size, identity_ess=float(w0.sum()**2/np.dot(w0,w0)),
                    estimates=theta.tolist(),
                    jackknife_se=(jack.std(axis=0)*np.sqrt(size-1)).tolist())

    assert w[4096:].sum() < 1.e-12
    return dict(beta=beta, seed=seed, sides=[12,6,3],
                controls=h.DRAW_CHECKS, disk_tail_4096_to_8192=float(w[4096:].sum()),
                columns="identity means then even contrasts for beta^5 psi^5, "
                        "beta^5 psi^3 psi(commutator), beta times disk cycle remainder",
                angles=angles.tolist(), checks=[record(samples//2),record(samples)],
                scope="Floating point conditional means. The contrast removes 1 and cos(t) "
                      "on one link. It does not measure a full extraction norm.")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trial", action="store_true")
    args = parser.parse_args()
    result = diagnostic()
    if args.trial:
        result["trial"] = conditional_trial()
    print(json.dumps(result, indent=2, allow_nan=False))
