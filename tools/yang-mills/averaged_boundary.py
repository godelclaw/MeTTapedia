"""Finite energy bounds on the boundary of the six-face configuration.

Run without options for all tests. The scalar checks use only exact arithmetic.
For the path checks use the dependencies of averaged_stress.py. Multipliers
and Gram rows may be proposed by a solver only because the proof replays
them using integer arithmetic, with explicit payment for every residual.
"""

import argparse
from fractions import Fraction as Q
from itertools import product
from math import ceil, floor, isqrt

from averaged_antipode import cos_upper


def link_test(g, links, cap, factor, tests):
    """Check S + sum a_i r_i on specified boxes. No orientation is assumed."""
    from averaged_stress import DEN, SCALE, endpoints, optimize, verify_words

    n = len(links)
    upper = [cap] * n
    p, q, rows, splits = optimize(
        g, [0.0] * n, [cap / 1000] * n, [0] * n, signs=[1] * n, factor=factor
    )
    assert p == [0] * n
    value = verify_words(
        links, [1] * n, g.table, g.faces, p, q, rows, factor, splits, upper
    )
    for lower, hi, linear, target in tests:
        assert all(t <= cap for t in hi)
        result = endpoints(
            value, [linear * SCALE] * n, q, lower, hi, [linear * 100] * n
        )
        print(
            "verified millionths",
            result * 10**6 // DEN,
            "minimum",
            target * 10000,
            flush=True,
        )
        assert result * 100 >= target * DEN


def half_space(k, c, s):
    """Cost on one side of a cut for an exceptional edge of length r."""
    from averaged_stress import ORIGIN, Geometry, cut_link, prices, split_words

    assert k in range(4) and c in range(4) and s in (-1, 1)

    def inside(f):
        return f[c] >= 0 if s < 0 else f[c] + (c in f[4:]) <= 1 + 2 * (c == k)

    g = Geometry((k, (k + 1) % 4))
    g.core()
    g.sides()
    g.raw = g.raw[:1]
    split_words(g, 0, k, ORIGIN, 2 if (k, c, s) == (1, 3, -1) else 1)
    g.faces = {f for f in g.faces if inside(f)}
    factor = prices(g.faces, inside)
    links = [(ORIGIN, k)]
    link_test(g, links, 70, factor, [([0], [28], 0, 432), ([0], [70], 8, 432)])
    link_test(g, links, 215, factor, [([70], [215], 8, 432)])
    # For r in [.215,.4], 2.61 + 8*.215 > 4.32.
    cut_link(k, c, s, 400)


def corner():
    """Two perpendicular negative rays meeting at their terminal vertex."""
    from averaged_stress import A, Geometry, prices, split_words

    for cap in (200, 300):
        g = Geometry((0, 1))
        g.table = {}
        g.raw = []
        g.groups = {}
        links = []
        for k in (2, 3):
            base = -2 * A[k]

            class Shifted(Geometry):
                def word(self, x, seq, base=base, g=g):
                    return g.word(x + base, seq)

            part = Shifted((k, (k + 1) % 4))
            part.core()
            part.sides()
            links.append((tuple(map(int, base)), k))
            g.raw.append(part.raw[0])
            for w in part.groups:
                g.clique(w)
            for f in part.faces:
                g.faces.add((*map(int, f[:4] + base), *f[4:]))
            if cap == 200:
                split_words(g, len(links) - 1, k, base, 1)
        low = [[0, 0]] if cap == 200 else [[200, 0], [0, 200]]
        target = 715 if cap == 200 else 703
        link_test(
            g, links, cap, prices(g.faces), [(l, [cap, cap], 8, target) for l in low]
        )


def mixed(k):
    # All endpoints lie on the grid 1/D. Retain the factors in the scales.
    D = 1 << 18
    cases = [(0, -D, 0, D)]
    counts = []
    while cases:
        a, x, c, h = cases.pop()
        assert h >= D // 1024
        A = a + h
        X = x + 2 * h
        C = c + h
        # 2v=(2-k)c, m=2-k
        m = 2 - k
        v = m * (c if m >= 0 else C)
        V = m * (C if m >= 0 else c)
        H = (
            max(498 * D * D, 1200 * D * D - 5 * (D - x) * (87 * D + 7 * x))
            + 200 * D * v
        )
        assert H > 0
        # 2 u = 4 a^2 -4 -(a+x)^2+4c^2-4 a (2v)
        U = (
            4 * a * a
            - 4 * D * D
            - max((a + x) ** 2, (A + X) ** 2)
            + 4 * c * c
            - 4 * max(a * V, A * V)
        )
        if (
            H * (H * D + 200 * min(a * U, A * U))
            >= 160000 * D * A * A * (4 - m * m) * C * C
        ):
            counts.append(h)
            continue
        z = min(abs(x), abs(X)) if x * X >= 0 else 0
        w = max(abs(x), abs(X))
        l = max(
            0,
            isqrt(D * D - w * w) - isqrt(D * D - a * a) - 1,
            isqrt(D * D - A * A) - isqrt(D * D - z * z) - 1,
        )
        if c * c * 4 + l * l > 4 * D * D:
            continue
        d = h // 2
        if not d:
            raise ArithmeticError((k, a, x, c))
        cases.extend(
            (a + i, x + 2 * j, c + b, d) for i in (0, d) for j in (0, d) for b in (0, d)
        )
    print(k, len(counts), D // min(counts))


def angles():
    D = 10**6
    step = Q(1, 500)

    def cost(t):
        assert 0 <= t <= Q(12, 5)
        c = cos_upper(t * t)
        return floor(D * (1 - c) * (87 + 7 * c) / 20)

    assert cost(Q(12, 5)) > 7020000
    # Lower bound for cos((pi+2.4)/4) = sin((pi-2.4)/4)
    assert 4 * (Q(74, 400) - Q(74, 400) ** 3 / 6) > Q(7, 10)
    trial = []
    upper = 0
    for j in range(1571):
        a, b = j * step, (j + 1) * step
        y = 1 - cos_upper(a * a)
        p = y * (809810 + y * (129820 + y * (34174 + y * 10877))) / 10**6
        u = (405156000 * b**2 - 1284800 * a**4 + 1983 * b**6) / 10**9
        if Q(187, 100) <= a < Q(249, 100):
            assert 5 * u < 6 * p
        # The second member of each pair may have any smaller angle.
        upper = max(upper, ceil(D * (u - p)))
        trial.append(upper)
    P = [cost(step * t / 3) for t in range(1571)]
    gap = 10**9
    for i in range(1200):
        m = [3 * P[max(j - i - 1, 0)] - 2 * y for j, y in enumerate(trial)]
        gap = min(gap, cost(i * step) + min(m) + min(m[1245:]) - 2579000)
    print(gap)
    assert gap > 200000


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions for certificate checks")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--test", choices=["angles", "corner", "cut"])
    parser.add_argument(
        "--axis",
        type=int,
        choices=range(4),
        help="Select the edge direction for --test cut",
    )
    args = parser.parse_args()
    if args.axis is not None and args.test != "cut":
        parser.error("--axis requires --test cut")
    if args.test in (None, "angles"):
        for k in range(1, 5):
            mixed(k)
        angles()
    if args.test in (None, "corner"):
        corner()
    if args.test in (None, "cut"):
        axes = range(4) if args.axis is None else [args.axis]
        for k, c, s in product(axes, range(4), (-1, 1)):
            print("cut", k, c, s, flush=True)
            half_space(k, c, s)


if __name__ == "__main__":
    main()
