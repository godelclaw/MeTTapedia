"""Print the small integer certificates consumed by the core minor checker."""

from fractions import Fraction
from itertools import chain, combinations
import json
from math import lcm

from blocks import CASES, parse, core, pivots, multiply


def inverse(a):
    n = len(a)
    aug = [
        list(map(Fraction, r + [int(i == j) for j in range(n)]))
        for i, r in enumerate(a)
    ]
    for i in range(n):
        k = next(k for k in range(i, n) if aug[k][i])
        aug[k], aug[i] = aug[i], aug[k]
        row = [v / aug[i][i] for v in aug[i]]
        for j in range(n):
            if j != i:
                aug[j] = [x - aug[j][i] * y for x, y in zip(aug[j], row)]
        aug[i] = row
    b = [v[n:] for v in aug]
    m = lcm(*(x.denominator for x in chain.from_iterable(b)))
    c = [[int(m * x) for x in row] for row in b]
    assert multiply(c, a) == [[m * int(i == j) for j in range(n)] for i in range(n)]
    k = m.bit_length() - 1
    assert 2**k == m
    return k, c


def pack(a, base, bias=0):
    z = 0
    for i, x in enumerate(chain.from_iterable(a)):
        assert 0 <= x + bias < base
        z += (x + bias) * base**i
    return str(z)


def record(t, h):
    pattern, r, _ = CASES[t][h - 1]
    a = parse(pattern)
    m = core(a, t)
    s, u = pivots(m)
    b = [[m[i][j] for j in u] for i in s]
    assert len(b) == r
    k, c = inverse(b)
    v = list(combinations(range(2 * t), t - h))
    return dict(
        rows=a,
        r=r,
        k=k,
        s=pack((v[i] for i in s), 2 * t),
        u=pack((v[j] for j in u), 2 * t),
        b=pack(b, 512, 256),
        c=pack(c, 512, 256),
    )


if __name__ == "__main__":
    print(
        json.dumps(
            {str(t) + str(h): record(t, h) for t in CASES for h in range(1, t + 1)},
            indent=2,
        )
    )
