"""Finite controls for denominator-constrained additive sections."""

from itertools import product, combinations_with_replacement
from collections import Counter


def norm(v):
    return sum(map(abs, v))


def marginals(v, q):
    return tuple(sum(v[i * q : (i + 1) * q]) for i in range(q)) + tuple(
        sum(v[i::q]) for i in range(q)
    )


def combine(a, b, c):
    return tuple(x + y - z for x, y, z in zip(a, b, c))


def cube(q):
    return tuple(product(range(q), repeat=2))


def special(q, i, j, o=0):
    # One row and one column contribution.
    v = Counter()
    v[o, o] += 1
    for x in range(q):
        if x != i:
            v[i, x] += 1
            v[o, x] -= 1
    v[o, j] += q - 2
    v[j, j] += 1
    v[j, o] -= 1
    return tuple(v[k] for k in cube(q))


def pairs():
    for q in range(3, 15):
        ids = cube(q)
        d = q - 1
        cols = {(i, j): special(q, i, j) for i, j in ids}
        for (i, j), v in cols.items():
            assert marginals(v, q) == tuple(
                d * int(a == b) for b in (i, j) for a in range(q)
            )
            assert v == combine(cols[i, 0], cols[0, j], cols[0, 0])
        assert sum(d - v[p] for p, v in enumerate(cols.values())) == d**3
        assert max(map(norm, cols.values())) == 3 * d - 2
    print("Pair constructions verified for alphabet sizes 3 through 14")


def exhaustive():
    # Every integer table with mass two and variation at most four is the
    # difference between three positive unit atoms and one negative atom.
    q = 3
    ids = cube(q)
    target = {
        tuple(2 * int(a == b) for b in (i, j) for a in range(q)): (i, j) for i, j in ids
    }
    choices = {ij: set() for ij in ids}
    for pos in combinations_with_replacement(range(9), 3):
        for neg in range(9):
            v = tuple(pos.count(x) - int(neg == x) for x in range(9))
            ij = target.get(marginals(v, 3))
            if ij is not None:
                choices[ij].add(v)
    assert all(len(s) == 5 for s in choices.values())
    bases = [(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)]
    count = 0
    winners = []
    for cols in product(*(choices[p] for p in bases)):
        count += 1
        c = dict(zip(bases, cols))
        for i, j in product((1, 2), repeat=2):
            c[i, j] = combine(c[i, 0], c[0, j], c[0, 0])
            if c[i, j] not in choices[i, j]:
                break
        else:
            full = tuple(c[p] for p in ids)
            assert max(map(norm, full)) == 4
            assert sum(v[a] == 2 for a, v in enumerate(full)) == 1
            winners.append(full)
    assert len(winners) == 18 and tuple(special(q, i, j) for i, j in ids) in winners
    # An anchored table adds the two limbs of a path and subtracts the hinge.
    for a, b in combinations_with_replacement(ids, 2):

        def path(i, j):
            return tuple(
                sum(
                    int(x == (i, y)) + int(x == (z, j)) - int(x == (z, y))
                    for z, y in (a, b)
                )
                for x in ids
            )

        assert max(norm(path(*ij)) for ij in ids) == 6
    print(
        "Ternary pair,",
        count,
        "bases,",
        len(winners),
        "optimal maps, all 45 anchor pairs lose",
    )


def binary():
    # With one missing interaction the kernel is the parity vector.
    # A single binary anchor changes exactly its opposite column.
    tests = 0
    for n in range(1, 7):
        M = 1 << n
        sign = [(-1) ** i.bit_count() for i in range(M)]
        for d in range(1, 2 * M + 2):
            k = (d + M - 1) // M
            m = [d // M + int(i < d % M) for i in range(M)]
            cols = [
                tuple(
                    d * int(i == j) - m[i ^ (M - 1)] * sign[i] * sign[j]
                    for j in range(M)
                )
                for i in range(M)
            ]
            assert all(
                sum(sign[i] * cols[i][j] for i in range(M)) == 0 for j in range(M)
            )
            for i, v in enumerate(cols):
                for l in range(n):
                    bit = 1 << l
                    assert all(
                        v[j] + v[j ^ bit] == d * int(j in (i, i ^ bit))
                        for j in range(M)
                        if not j & bit
                    )
            assert max(map(norm, cols)) == d + (M - 2) * k
            tests += 1
    print(tests, "binary cases including nondivisible denominators")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    pairs()
    exhaustive()
    binary()
