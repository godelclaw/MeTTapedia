"""Block diagonalization of the weighted subset test. All computations are exact."""

from subsets import rank, paired, determinant
from itertools import combinations as choose
from random import Random
from math import comb
from fractions import Fraction


def core(rows, t):
    return paired(2 * t, t - len(rows), b=[row for row in rows for _ in range(2)])


def pivots(m, p=3):
    piv = {}
    for i, r in enumerate(m):
        v = list(r)
        for j in range(len(v)):
            z = v[j] % p
            if z:
                if j in piv:
                    v = [(a - z * b) % p for a, b in zip(v, piv[j][1])]
                else:
                    piv[j] = (i, [(a * pow(z, -1, p)) % p for a in v])
                    break
    return [v[0] for v in piv.values()], list(piv)


def ideal(rows, t):
    """Rows are the core row forms times all squarefree monomials of degree t-h-1."""
    k = t - len(rows)
    if not k:
        return 0
    return rank(
        [
            [
                sum(r[i] for i in set(s) - set(u)) if set(u) <= set(s) else 0
                for s in choose(range(2 * t), k)
            ]
            for u in choose(range(2 * t), k - 1)
            for r in rows
        ],
        3,
    )


def parse(pattern):
    return [[{"-": -1, "0": 0, "1": 1}[a] for a in word] for word in pattern.split()]


# Each list certifies ranks for h=1 through t. The patterns have length 2t.
CASES = {
    2: [("1111", 3, -4), ("1100 0011", 1, 2)],
    3: [("111111", 9, 13), ("111001 011110", 4, 10), ("110000 001100 000011", 1, 3)],
    4: [
        ("11111111", 29, -42),
        ("1-0-1-0- 01101-11", 13, -30),
        ("010--001 --10011- 11010010", 5, -19),
        ("11000000 00110000 00001100 00000011", 1, 4),
    ],
}


def attest(t):
    totals = [comb(2 * t, t)]
    for h, (pattern, r, power) in enumerate(CASES[t], 1):
        a = parse(pattern)
        assert len(a) == h and all(len(row) == 2 * t for row in a)
        m = core(a, t)
        rows, cols = pivots(m)
        delta = determinant([[m[i][j] for j in cols] for i in rows])
        assert len(rows) == len(cols) == r and delta == (
            1 if power > 0 else -1
        ) * 2 ** abs(power)
        assert ideal(a, t) == len(m) - r
        print("t h rank ideal determinant", t, h, r, len(m) - r, delta)
        totals.append(r)
    return totals


def multiply(x, y):
    return [[sum(a * b for a, b in zip(u, v)) for v in zip(*y)] for u in x]


def transform(t, rows):
    """Express products of centered private letters and ordinary core letters."""
    d = len(rows)
    m = 2 * t
    ids = list(map(frozenset, choose(range(d + m), t)))

    def parts(s):
        return frozenset(i - m for i in s if i >= m), frozenset(i for i in s if i < m)

    def expansion(s):
        h, y = parts(s)
        a = {y: 1}
        for i in sorted(h):
            b = {}
            for v, f in a.items():
                for j, c in enumerate(
                    [-x for x in rows[i]] + [int(l == i) for l in range(d)]
                ):
                    if c and j not in v:
                        w = v | {j}
                        b[w] = b.get(w, 0) + c * f
            a = b
        return [a.get(u, 0) for u in ids]

    p = list(map(expansion, ids))
    assert determinant(p) == 1
    raw = paired(
        m + d, t, b=[r + [int(i == j) for j in range(d)] for i, r in enumerate(rows)]
    )
    full = multiply(multiply(p, raw), list(zip(*p)))
    for i, s in enumerate(ids):
        for j, u in enumerate(ids):
            if parts(s)[0] != parts(u)[0]:
                assert full[i][j] == 0
    rs = {p: 0 for p in (2, 3, 5, 7)}
    for h in range(min(t, d) + 1):
        for H in choose(range(d), h):
            sub = [i for i, s in enumerate(ids) if parts(s)[0] == set(H)]
            target = core([rows[i] for i in H], t)
            assert [[full[i][j] for j in sub] for i in sub] == [
                [(-1) ** h * x for x in row] for row in target
            ]
            for p in rs:
                rs[p] += rank(target, p)
    assert rs == {p: rank(raw, p) for p in rs}
    return rs


def trials():
    rng = Random(27)
    for t, d in [(1, 3), (2, 3), (2, 4), (3, 2), (4, 1)]:
        a = [[rng.randrange(-2, 3) for _ in range(2 * t)] for _ in range(d)]
        print("Rank comparison", t, d, transform(t, a))
        transform(t, [[1] * (2 * t)] * d)
    # A degenerate systematic choice can lose rank in every characteristic.
    assert transform(2, [[0] * 4, [0] * 4])[3] == 6


def totals():
    for t in (2, 3, 4):
        r = attest(t)
        for n in {2 * t, 6 * t, 10}:
            d = n - 2 * t
            total = sum(comb(d, h) * x for h, x in enumerate(r))
            print("n t test rank and ratio", n, t, total, Fraction(total, r[0]))
            if n == 24:
                assert total == 6714
            if n == 18:
                assert total == 612
            if n == 12:
                assert total == 58
    assert Fraction(6714, 70) ** 3 > Fraction(612, 20) ** 4
    assert Fraction(6714, 70) > Fraction(58, 6) ** 2


if __name__ == "__main__":
    totals()
    trials()
