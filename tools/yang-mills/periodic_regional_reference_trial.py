"""Exact rational Taylor test for the four-dimensional periodic one-root core.

The Fourier transform is an unnormalized Walsh transform on sixteen cells.
All current links are fixed to one except direction 0 at parity (1,0,0,0).
On the older period-four lattice this solves the actual quadratic lift in
the cell tree gauge. Each older lift is a trial in the full SU(2) history.
"""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import hashlib
import json

DIRECTIONS = range(4)
PLANES = tuple(combinations(DIRECTIONS, 2))
CORNERS = tuple(product(range(2), repeat=4))
CELLS = tuple(product(range(4), repeat=4))
ROOT = (1, 0, 0, 0)


def step(x, axis, size):
    return tuple((v + (d == axis)) % size for d, v in enumerate(x))


def character(freq, x):
    return 1 - 2 * (sum(k * n for k, n in zip(freq, x)) % 2)


def is_tree(x, mu):
    return x[mu] == 0 and all(x[nu] == 0 for nu in range(mu + 1, 4))


FREE = tuple((x, mu) for x in CORNERS for mu in DIRECTIONS if not is_tree(x, mu))
INDEX = {e: j for j, e in enumerate(FREE)}


def row(terms):
    vals = [0] * len(FREE)
    for x, mu, sign in terms:
        j = INDEX.get((x, mu))
        if j is not None:
            vals[j] += sign
    return vals


def solve_integer_system(matrix, force):
    """Fraction-free elimination with an exact residual check."""
    size = len(force)
    work = [list(r) + [v] for r, v in zip(matrix, force)]
    previous = 1
    for k in range(size - 1):
        pivot = work[k][k]
        assert pivot != 0
        for i in range(k + 1, size):
            cross = work[i][k]
            for j in range(k + 1, size + 1):
                value = pivot * work[i][j] - cross * work[k][j]
                work[i][j], remainder = divmod(value, previous)
                assert remainder == 0
            work[i][k] = 0
        previous = pivot
    solution = [F(0)] * size
    for i in range(size - 1, -1, -1):
        rest = sum(work[i][j] * solution[j] for j in range(i + 1, size))
        solution[i] = (F(work[i][-1]) - rest) / work[i][i]
    assert all(sum(a * x for a, x in zip(r, solution)) == v
               for r, v in zip(matrix, force))
    return tuple(solution)


def lift(freq):
    # Fourier shift on a fine parity changes the coarse cell only when a
    # parity-one coordinate crosses that cell's upper edge.
    def sign(x, mu):
        return 1 - 2 * (x[mu] * freq[mu])

    curl = [row([(x, mu, 1), (step(x, mu, 2), nu, sign(x, mu)),
                 (step(x, nu, 2), mu, -sign(x, nu)), (x, nu, -1)])
            for x in CORNERS for mu, nu in PLANES]
    # Ordered endpoint connectors consist of tree links in this gauge.
    # q16 sums the sixteen translated straight pairs before averaging.
    q16 = [row([(x, mu, 1) for x in CORNERS] +
               [(step(x, mu, 2), mu, sign(x, mu)) for x in CORNERS])
           for mu in DIRECTIONS]
    matrix = [[64 * sum(r[i] * r[j] for r in curl) + sum(r[i] * r[j] for r in q16)
               for j in range(len(FREE))] for i in range(len(FREE))]
    force = [16 * character(freq, ROOT) * value for value in q16[0]]
    return solve_integer_system(matrix, force)


def word_phases(field, x, mu):
    values = []
    for parity in CORNERS:
        u = tuple((2 * x[d] + parity[d]) % 4 for d in DIRECTIONS)
        values.append(field[u, mu] + field[step(u, mu, 4), mu])
    return values


def cost_coefficients(lifts):
    fine = {(x, mu): F(0) for x in CELLS for mu in DIRECTIONS}
    for x in CELLS:
        parity = tuple(z % 2 for z in x)
        cell = tuple(z // 2 for z in x)
        for mu in DIRECTIONS:
            idx = INDEX.get((parity, mu))
            if idx is not None:
                fine[x, mu] = sum(character(f, cell) * v[idx] for f, v in lifts.items()) / 16
    curls = [fine[x, mu] + fine[step(x, mu, 4), nu] - fine[step(x, nu, 4), mu] - fine[x, nu]
             for x in CELLS for mu, nu in PLANES]
    action2 = sum(c**2 for c in curls) / 2
    action4 = -sum(c**4 for c in curls) / 24
    soft2, soft4 = F(0), F(0)
    for x in CORNERS:
        for mu in DIRECTIONS:
            a = word_phases(fine, x, mu)
            m = sum(a) / 16
            r = m - int(x == ROOT and mu == 0)
            var = sum((v - m)**2 for v in a) / 16
            third = sum((v - m)**3 for v in a) / 16
            soft2 += 2 * r**2
            soft4 -= (4 * r * third + 6 * r*r * var + r**4) / 6
    return action2, action4, soft2, soft4


def symbol(freq, mu, nu):
    k = sum(freq)
    if k == 0:
        return F(1)
    w = [1 / (F(1, 4) + F(1, 8*k * (1 + e))) for e in freq]
    return w[mu] * w[nu] / (4 * sum(w[a] for a in DIRECTIONS if freq[a]))


def reference_coefficients():
    a = sum(symbol(f, 0, nu) * (1 - character(f, step((0, 0, 0, 0), nu, 2)))**2
            for f in CORNERS for nu in range(1, 4)) / 16
    b = sum(symbol(f, 0, nu) * (1 + character(f, step((0, 0, 0, 0), nu, 2)))**2
            for f in CORNERS for nu in range(1, 4)) / 16
    return a, b


if __name__ == '__main__':
    assert len(FREE) == 49
    lifts = {f: lift(f) for f in CORNERS}
    action2, action4, soft2, soft4 = cost_coefficients(lifts)
    a, b = reference_coefficients()
    incoming2 = action2 + soft2
    incoming4 = action4 + soft4
    reference2 = a / 2
    reference4 = b / 8 - a / 6
    gap4 = reference4 - incoming4
    assert incoming2 == reference2
    assert gap4 > F(3, 100)
    values = dict(A=a, B=b, quadratic=reference2, wilson_quartic=action4, soft_quartic=soft4,
                  trial_quartic=incoming4, reference_quartic=reference4, fourth_gap=gap4)
    out = dict(variables=len(FREE), frequencies=len(CORNERS), exact_linear_residual='0',
               script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
               fractions={k: str(v) for k, v in values.items()},
               decimals={k: float(v) for k, v in values.items()})
    print(json.dumps(out, indent=2))
