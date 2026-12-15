"""Upper certificate for changing six SU(2) plaquettes at one middle link.

Run python3 averaged_six.py with NumPy and SciPy. Optimization supplies
rational angles in a single circle. Integer Taylor bounds then check the
original energy, including all links outside the six plaquettes.
"""

import math
from functools import lru_cache
from itertools import combinations, product

import numpy as np
from scipy.optimize import minimize
from scipy.sparse import coo_matrix

ORIGIN = (0, 0, 0, 0)
BITS = tuple(product(range(2), repeat=4))
LINKS = tuple(product(product(range(-2, 4), repeat=4), range(4)))
SQUARES = tuple(product(product(range(-3, 4), repeat=4), combinations(range(4), 2)))
MIDDLE = tuple(product(product(range(-2, 2), repeat=4), range(4)))
UNIT = 10**6
SCALE = 10**12


def trace(x, w):
    """Signed occurrence of each positively oriented link."""
    p = list(x)
    for k in w:
        j = abs(k) - 1
        if k < 0:
            p[j] -= 1
        yield (tuple(p), j), (1 if k > 0 else -1)
        if k > 0:
            p[j] += 1


def square(p):
    x, (i, j) = p
    return trace(x, (i + 1, j + 1, -1 - i, -1 - j))


def path(e, bit):
    x, i = e
    w = tuple(j + 1 for j, t in enumerate(bit) if t)
    return trace(
        tuple(2 * y for y in x), (*w, i + 1, i + 1, *(-k for k in reversed(w)))
    )


def stencil():
    index = {link: i for i, link in enumerate(LINKS)}

    def build(rows):
        cols = []
        vals = []
        row = []
        for i, w in enumerate(rows):
            for e, sgn in w:
                if e in index:
                    row.append(i)
                    cols.append(index[e])
                    vals.append(sgn)
        mat = coo_matrix(
            (vals, (row, cols)), shape=(i + 1, len(index)), dtype=float
        ).tocsr()
        mat.eliminate_zeros()
        return mat

    return build(square(p) for p in SQUARES), build(
        path(e, b) for e in MIDDLE for b in BITS
    )


def propose(D, Q, k):
    sign = np.ones(len(MIDDLE))
    sign[MIDDLE.index((ORIGIN, k))] = -1

    def objective(x, eps):
        f = D @ x
        y = (Q @ x).reshape(-1, 16)
        cy = np.cos(y)
        sy = np.sin(y)
        c = cy.mean(axis=1)
        s = sy.mean(axis=1)
        r = np.sqrt(c * c + s * s + eps * eps)
        v = np.sum(1 - np.cos(f)) + 4 * np.sum(r - sign * c)
        g = D.T @ np.sin(f) + Q.T @ (
            (sy * (sign - c / r)[:, None] + cy * (s / r)[:, None]).reshape(-1) / 4
        )
        return v, g

    start = np.random.default_rng(42).standard_normal(len(LINKS)) * 0.04
    for eps in (0.06, 0.01, 0.001, 0.0001, 0.000001, 1.0e-10):
        res = minimize(
            objective,
            start,
            args=(eps,),
            jac=True,
            method="L-BFGS-B",
            options={"maxiter": 450, "gtol": 1.0e-8, "ftol": 1.0e-14},
        )
        start = res.x
    return {link: round(float(u) * UNIT) for link, u in zip(LINKS, start)}


@lru_cache(maxsize=16384)
def trig(t):
    """Enclose cosine and sine of t/UNIT in units of 1/SCALE."""
    assert type(t) is int
    if not t:
        return (SCALE, SCALE, 0, 0)
    n = 18
    fac = math.factorial(n)
    den = fac * UNIT**n
    values = [0, 0]
    for i in range(n):
        values[i % 2] += (
            (-1) ** (i // 2) * t**i * UNIT ** (n - i) * (fac // math.factorial(i))
        )
    rem = abs(t) ** n
    return tuple(
        y
        for v in values
        for y in ((v - rem) * SCALE // den, -((-(v + rem)) * SCALE // den))
    )


def phase(f, w):
    return sum(s * f.get(e, 0) for e, s in w)


def verify(f, k):
    assert set(f) <= set(LINKS) and all(type(t) is int for t in f.values())
    cost = sum(SCALE - trig(phase(f, square(p)))[0] for p in SQUARES)
    total = 4 * cost
    flip = {(ORIGIN, k): 1}
    # A nonzero middle path has a vertex in the support box.
    # All its vertices have coordinates between 2*x and 2*x+3.
    for e in MIDDLE:
        a, b, c, d = map(sum, zip(*(trig(phase(f, path(e, z))) for z in BITS)))
        # a..b and c..d enclose the sums of 16 real and imaginary parts.
        r = math.isqrt(max(a * a, b * b) + max(c * c, d * d)) + 1
        total += r + (b if e in flip else -a)
    # Check every affected last mean. The field at this level has
    # values in {1,-1}; phase(flip,w) counts occurrences modulo two.
    tags = [p for p in SQUARES if phase(flip, square(p)) % 2]
    assert len(tags) == 6 and all(k in dirs for x, dirs in tags)
    final = {
        e: sum((-1 if phase(flip, path(e, z)) % 2 else 1) for z in BITS) for e in MIDDLE
    }
    assert min(final.values()) >= 0
    assert final[(ORIGIN, 3)] == (16 - (16 >> k) if k < 3 else 12)
    assert total * 1000 < (0, 6982, 6958, 6942)[k] * 4 * SCALE
    print(
        k,
        "upper millionths",
        -(-total * 10**6 // (4 * SCALE)),
        "last temporal numerator",
        final[(ORIGIN, 3)],
    )


if __name__ == "__main__":
    D, Q = stencil()
    for k in (1, 2, 3):
        verify(propose(D, Q, k), k)
