"""Finite controls for advice, correlation budgets and symmetry."""

from fractions import Fraction
from itertools import product
from math import comb


def cap(n, d):
    return max(
        [
            k
            for k in range(1, n + 1)
            if Fraction(comb(k - 1, (k - 1) // 2), 1 << (k - 1)) >= d
        ]
        + [0]
    )


def truth(n):
    N = 1 << n
    wires = [sum(1 << x for x in range(N) if x >> i & 1) for i in range(n)]
    corr = [tuple(N - 2 * (f ^ w).bit_count() for w in wires) for f in range(1 << N)]
    for s in range(1, 1 << n):
        targets = [i for i in range(n) if s >> i & 1]
        k = len(targets)
        majority = sum(1 << x for x in range(N) if 2 * (s & x).bit_count() >= k)
        predicted = N * Fraction(comb(k - 1, (k - 1) // 2), 1 << (k - 1))
        assert {corr[majority][i] for i in targets} == {predicted}
        # Test all Boolean decoders, including ones using outside coordinates.
        assert max(min(row[i] for i in targets) for row in corr) == predicted
        assert max(sum(row[i] for i in targets) for row in corr) == predicted * k
    return corr


def hall(n, corr):
    N = 1 << n
    thresholds = [Fraction(v, N) for v in range(N + 1)]
    ok = {
        d: {sum(1 << i for i, v in enumerate(row) if v >= N * d) for row in corr}
        for d in thresholds
    }
    assert all(
        max(m.bit_count() for m in masks) == cap(n, d) for d, masks in ok.items()
    )
    tests = winners = 0
    for allowed in product(range(4), repeat=n):
        eligible = [
            sum(1 << i for i, a in enumerate(allowed) if a >> j & 1) for j in range(2)
        ]
        supply = [
            (s.bit_count(), bool(s & eligible[0]), bool(s & eligible[1]))
            for s in range(1, N)
        ]
        for d, e in product(thresholds, repeat=2):
            c, b = cap(n, d), cap(n, e)
            feasible = all(r <= j * c + k * b for r, j, k in supply)
            actual = any(
                ((left & eligible[0]) | (right & eligible[1])) == N - 1
                for left, right in product(ok[d], ok[e])
            )
            assert feasible == actual
            tests += 1
            winners += int(actual)
    return tests, winners


def order():
    for n in range(1, 33):
        # One symbol short at exact agreement. Two decoders suffice.
        pairs = [set(range(n)), set(range(1, n + 1))]
        assert all(len(s) == n for s in pairs)
        assert pairs[0] | pairs[1] == set(range(n + 1))
        assert cap(n + 1, Fraction(501, 1000)) == 1
        assert cap(n + 1, Fraction(1, 2)) == min(3, n + 1)
        for i in range(n + 1):
            permutation = list(range(n + 1))
            permutation[0], permutation[i] = permutation[i], permutation[0]
            assert permutation[0] == i
    assert cap(100, Fraction(3, 8)) == 5


if __name__ == "__main__":
    responses = tests = winners = 0
    for n in range(1, 5):
        c = truth(n)
        responses += len(c)
        if n <= 3:
            total, yes = hall(n, c)
            tests += total
            winners += yes
    order()
    print(responses, "responses,", tests, "restricted menus,", winners, "feasible")
