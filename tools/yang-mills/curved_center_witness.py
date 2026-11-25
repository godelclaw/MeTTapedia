#!/usr/bin/env python3
"""Check a side-five curvature witness for the two-step Wilson tangent.

The input is an integer retained link potential divided by a common
positive denominator. Both Gaussian kernels have strength four. The
Fourier calculation retains the diagonal alias noise and the exact
longitudinal projection. It uses integer curl constraints and outward
interval evaluation on algebraic twentieth roots of unity. Run with
Python and mpmath. The computation is outside Lean.
"""
from functools import cache
from itertools import product
import json
from pathlib import Path

from mpmath import iv

iv.dps = 40
side = 5
src = json.loads(Path(__file__).with_suffix(".json").read_text())
assert src['side'] == side and src['depth'] == 1
parity = tuple(src['parity'])
assert len(parity) == 4 and all(a in (0, 1) for a in parity)
bits = tuple(product((0, 1), repeat=4))
points = tuple(product(range(side), repeat=4))
denominator = src['denominator']
assert type(denominator) is int and 0 < denominator < 2**48
assert len(src['potential']) == len(points)
assert all(len(row) == 4 and all(type(a) is int for a in row) for row in src['potential'])
potential = dict(zip(points, src['potential']))


def step(x, mu):
    return tuple((a + 1) % side if i == mu else a for i, a in enumerate(x))


maximum_curl = max(
    abs(potential[step(x, mu)][nu] - potential[x][nu]
        - potential[step(x, nu)][mu] + potential[x][mu])
    for x in points for mu in range(4) for nu in range(mu + 1, 4)
)
assert maximum_curl == denominator

# cos(pi/5)=(1+sqrt(5))/4; the generator is cos(pi/10)+i sin(pi/10).
cos5 = (1 + iv.sqrt(5)) / 4
unit = iv.mpc(iv.sqrt((1 + cos5) / 2), iv.sqrt((1 - cos5) / 2))
root = [iv.mpc(1)]
for k in range(9):
    root.append(root[-1] * unit)
root.extend([-z for z in tuple(root)])

def conj(z):
    return iv.mpc(z.real, -z.imag)


def norm_sq(z):
    return z.real**2 + z.imag**2


def root_at(k):
    return root[k % 20]


# For a fine alias r of a current coordinate k, r uses exponent k+10b.
D = [norm_sq(z - 1) for z in root]
W = [norm_sq(z + 1) / 4 for z in root]

@cache
def prior_sorted(k):
    # Width-four soft noise at depth one, plus the bare Maxwell aliases.
    out = [iv.mpf(1) / 4 for _ in range(4)]
    for v in bits:
        numbers = [a + 10 * b for a, b in zip(k, v)]
        w = [W[i] for i in numbers]
        coefficient = w[0] * w[1] * w[2] * w[3]
        denom = 4 * sum(D[i] for i in numbers)
        assert denom > 0
        for mu in range(4):
            out[mu] += coefficient * w[mu] / denom
    return out


def prior_diagonal(k):
    reflected = [min(a, 10 - a) for a in k]
    order = sorted(range(4), key=reflected.__getitem__)
    out = prior_sorted(tuple(reflected[i] for i in order))
    return [out[order.index(i)] for i in range(4)]


total = iv.mpc(0)
for index in points:
    if not any(index):
        continue
    # Exact integer Fourier buckets, followed by algebraic root weights.
    bucket = [[0] * 4 for _ in range(side)]
    for x, links in potential.items():
        phase_index = sum(a * b for a, b in zip(index, x)) % side
        for mu, value in enumerate(links):
            bucket[phase_index][mu] += value
    c = [sum(bucket[v][mu] * root_at(-4 * v) for v in range(side))
         / denominator for mu in range(4)]
    grad = [root_at(4 * i) - 1 for i in index]
    delta = [iv.mpf(1) / 4 for _ in range(4)]
    fine = []
    for bit in bits:
        q = tuple(i + 5 * a for i, a in zip(index, bit))
        e = [root_at(2 * k) for k in q]
        block = (1 + e[0]) * (1 + e[1]) * (1 + e[2]) * (1 + e[3]) / 16
        b = [block * (1 + z) for z in e]
        cov = prior_diagonal(q)
        for mu in range(4):
            delta[mu] += norm_sq(b[mu]) * cov[mu] / 16
        fine.append((q, e, b, cov))
    grad_budget = sum(norm_sq(grad[i]) / delta[i] for i in range(4))
    assert grad_budget > 0
    gauge = sum(conj(grad[i]) * c[i] / delta[i] for i in range(4)) / grad_budget
    z = [(c[i] - grad[i] * gauge) / delta[i] for i in range(4)]
    for q, e, b, cov in fine:
        phase = root_at(2 * sum(a * h for a, h in zip(q, parity)))
        term = (e[0] - 1) * cov[1] * conj(b[1]) * z[1] - (e[1] - 1) * cov[0] * conj(b[0]) * z[0]
        total += phase * term / (16 * side**4)
assert total.imag.a <= 0 <= total.imag.b
margin_test = total.real * 141 / 100
assert iv.mpf(141)**2 < iv.mpf(2) * 100**2
assert iv.mpf(50130) / 10**5 < margin_test < iv.mpf(50131) / 10**5
print('side=', side, 'current_depth=1', 'parity=', parity)
print('coarse curl budget exactly <=1 (scaled by maximum integer curl=', denominator, ')')
print('conditioned current F01 in', total.real)
print('for 141/100 < sqrt(2) in the retained curvature envelope, current F01/thermal radius in', margin_test)
print('imaginary enclosure', total.imag)
