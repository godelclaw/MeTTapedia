"""Exact ordered-word check of a one-layer SU(2) star lift.

Arithmetic is in rational quaternions. The action is summed over
every positive plaquette touching a changed link in the infinite grid.
The centered means are evaluated by the defining path list, including
the two connectors. Only the eight links touching the anchor can see
the prescribed links. The printed figures are exact fractions.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product


AXES = range(4)
ZERO = (0,) * 4
SIGNS = (-1, 1)
DIRECTIONS = tuple(product(AXES, SIGNS))
C, S = F(99, 101), F(20, 101)


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def scale(a, x):
    return tuple(a * b for b in x)


def tip(i, sign=1):
    return tuple(sign if k == i else 0 for k in AXES)


ONE = tip(0)


def inverse(x):
    a, b, c, d = x
    return a, -b, -c, -d


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def links():
    field = {}

    def put(x, u, v):
        y = add(x, u)
        assert mul(v, inverse(v)) == ONE
        assert (x, y) not in field
        field[x, y] = v
        field[y, x] = inverse(v)

    for i, e in DIRECTIONS:
        p = tip(i, e)
        put(ZERO, p, p)
        for j, d in DIRECTIONS:
            if j != i:
                q = tip(j, d)
                put(p, q, add(scale(C, ONE), scale(S, mul(inverse(p), q))))
    assert len(field) == 112
    return field


def word(field, x, steps):
    g = ONE
    for v in steps:
        y = add(x, v)
        u = field.get((x, y))
        if u is not None:
            g = mul(g, u)
        x = y
    return g


def action(field):
    faces = set()
    for x, y in field:
        i = next((h for h in AXES if y[h] == x[h] + 1), None)
        if i is None:
            continue
        for j in AXES:
            if j != i:
                for z in (x, add(x, tip(j, -1))):
                    faces.add((z, min(i, j), max(i, j)))
    costs = Counter()
    for x, i, j in faces:
        g = word(field, x, [tip(i), tip(j), tip(i, -1), tip(j, -1)])
        costs[1-g[0]] += 1
    assert costs == Counter({1-2*C*S: 24, 1-C: 48, S*S: 96})
    return sum(k*v for k, v in costs.items())


def paths(field, k):
    b = 2*k + 1
    count = 0
    sums = [ZERO] * 8
    for z in product(range(-k, k+1), repeat=4):
        for order in permutations(AXES):
            start = [tip(i, 1 if z[i] > 0 else -1) for i in order for _ in range(abs(z[i]))]
            end = [scale(-1, v) for v in reversed(start)]
            for r, (i, e) in enumerate(DIRECTIONS):
                g = word(field, ZERO, start + [tip(i, e)]*b + end)
                sums[r] = add(sums[r], g)
            count += 1
    assert count == 24*b**4
    radius = (b + 6*(k+1)*S + 6*(k-1)*S**2 + 12*C*S**2) / b**4
    for g, (i, e) in zip(sums, DIRECTIONS):
        assert g == scale(count*radius, tip(i, e)), (g, i, e)
    return radius


if __name__ == '__main__':
    field = links()
    cost = action(field)
    print("action", cost)
    for k in (1, 2):
        m = paths(field, k)
        print("side", 2*k + 1, "radius", m, "total upper bound", cost + 16*m)
