"""Direct checks of the equation count for independent conference sections."""
from itertools import combinations, product
from math import comb

from check_equations import inputs, triple_polynomial
from check_golay import C
from check_observations import degree
from spin_certificate import code
from spins import pairs, residue


def row_rank(rows):
    """Gaussian elimination over F3."""
    pivots = {}
    for row in rows:
        a = list(row)
        for i in range(len(a)):
            if not a[i]:
                continue
            if i not in pivots:
                pivots[i] = [x * a[i] % 3 for x in a]
                break
            a = [(x - a[i] * y) % 3 for x, y in zip(a, pivots[i], strict=True)]
    return len(pivots)


def features(xs):
    bits = [(x >> j) & 1 for x in xs for j in range(5)]
    return [1] + bits + [x*y for x, y in combinations(bits, 2)]


def cross_polynomial():
    return (1,) + tuple(residue(sum(C[k][i]*C[k][j] for k in (0, 3)))
                        for i, j in pairs(6))


def evaluate(coeffs, val):
    s = [1] + [1 - 2*((val >> i) & 1) for i in range(5)]
    return (coeffs[0] + sum(c*s[i]*s[j] for c, (i, j) in
                            zip(coeffs[1:], pairs(6), strict=True))) % 3


def main():
    good, triples, bad = inputs()
    signals = dict(zip(bad, triples, strict=True))
    signals.update((x, ()) for x in good)
    check1 = triple_polynomial((0, 1, 2))
    check2 = cross_polynomial()
    assert code(6, check2) == 0x8088d0e0a8d9e9dae2e3eb
    tests = [(evaluate(check1, x), evaluate(check2, x)) for x in range(32)]
    for x, (a, b) in enumerate(tests):
        t = signals[x]
        assert a == sum(i < 3 for i in t) % 3
        assert b == sum(i in (0, 3) for i in t) % 3
        assert a != 0 or b in (0, 1)
    # Rank 5 of one signal space, separating degree 3 even with one label omitted.
    assert row_rank([[int(i in t) for i in range(6)] for t in triples]) == 5
    for omit in range(7):
        states = [()] + [t for t in triples if omit not in t]
        bits = [tuple(int(i in t) for t in states) for i in range(6)]
        assert degree(bits, (1,)+(0,)*(len(states)-1), 3) == 3

    for r in range(1, 4):
        # Ties identify the duplicate bits. Include every mixed monomial.
        dim = 1 + 5*r + comb(5*r, 2)
        rank = row_rank(features(xs) for xs in product(good, repeat=r))
        assert dim - rank == 5*r
        tally = 0
        for xs in product(range(32), repeat=r):
            a = [tests[x][0] for x in xs]
            b = [tests[x][1] for x in xs]
            eq = a + [sum(b[i:i+2]) % 3 for i in range(0, r, 2)]
            assert len(eq) == (3*r+1)//2
            assert (not any(eq)) == all(x in good for x in xs)
            tally += not any(eq)
        assert tally == 12**r
        print(f"{r} blocks, {dim} coefficients, rank {rank}, "
              f"nullity {dim-rank}, {tally} zeros on {32**r} diagonal words")


if __name__ == "__main__":
    main()
