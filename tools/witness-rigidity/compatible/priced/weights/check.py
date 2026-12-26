"""Finite controls for the integer observations and the dense degree-two matrices."""

from collections import Counter
from itertools import combinations, permutations, product
from math import factorial, prod


def cube_controls(k):
    # All injections into an interval with one more slot than vertices.
    n = 2**k
    pairs = [
        [(x, x | bit) for x in range(n) if x & bit == 0]
        for bit in (1 << i for i in range(k))
    ]
    exact = 0
    runner = None
    for f in permutations(range(n + 1), n):
        increments = [[f[y] - f[x] for x, y in edges] for edges in pairs]
        weights = [max(map(abs, d)) for d in increments]
        excess = 3 * sum(w * w for w in weights) - (n * n - 1)
        assert excess >= 0
        m = n // 2
        for w, d in zip(weights, increments):
            assert 3 * ((m * w) ** 2 - sum(d) ** 2) <= m * m * excess
        binary = sorted(weights) == [1 << i for i in range(k)] and all(
            len(set(d)) == 1 for d in increments
        )
        assert (excess == 0) == binary
        if binary:
            assert max(f) - min(f) == n - 1
            exact += 1
        elif runner is None or excess < runner:
            runner = excess
    assert exact == 2 * n * factorial(k)
    print(
        "Cube dimension",
        k,
        "injections",
        factorial(n + 1),
        "exact",
        exact,
        "next excess",
        runner,
    )


def parity(p):
    return sum(a > b for j, a in enumerate(p) for b in p[j + 1 :]) % 2


def determinant(rows, cols):
    terms = Counter()
    for p in permutations(range(len(rows))):
        deg = [0] * 3
        for row, j in zip(rows, p):
            for i in row[cols[j]]:
                deg[i] += 1
        terms[tuple(deg)] += (-1) ** parity(p)
    return {e: v for e, v in terms.items() if v}


def special(terms, weights):
    sums = Counter()
    for e, v in terms.items():
        sums[sum(a * b for a, b in zip(e, weights))] += v
    return any(sums.values())


def minors():
    # Entire set of square submatrices, direct expansion without row operations.
    rows = dense(2)
    for n, full, loss in [
        (1, 48, (0, 0, 0)),
        (2, 324, (124, 24, 16)),
        (3, 720, (528, 44, 38)),
        (4, 452, (452, 20, 20)),
    ]:
        polys = [
            determinant(r, c)
            for r in combinations(rows.values(), n)
            for c in combinations(range(4), n)
        ]
        controls = [p for p in polys if p]
        counts = [sum(not special(p, (1, 2, z)) for p in controls) for z in range(10)]
        assert len(controls) == full and counts == list(loss) + [0] * 7
        print(
            "Size",
            n,
            "minors",
            len(polys),
            "generically full",
            full,
            "lost at z weights 0 to 9",
            counts,
        )
    for a, b, z in product(range(5), repeat=3):
        pass_all = True
        for s in product((-1, 0, 1), repeat=2):
            if s == (0, 0):
                continue
            r = [rows[i, v, h] for h in (0, 1) for i, v in enumerate(s)]
            p = determinant(r, range(4))
            assert p
            if not special(p, (a, b, z)):
                pass_all = False
        assert pass_all == (z > 0 and len({0, a, b, a + b}) == 4)


def dense(k):
    # Encode a squarefree monomial by the set of variable indices.
    one = frozenset()
    z = {k}
    rows = {}
    for i, sign in product(range(k), (-1, 0, 1)):
        dummy = [frozenset(z) if j == i else one for j in range(k)]
        lo = [one] * k
        hi = [one] * k
        for j, chosen in [(i, 1), ((i + 1) % k, -1)]:
            lo[j] = frozenset({i}) if sign == chosen else one
            hi[j] = lo[j] | z
        rows[i, sign, 0] = dummy + lo
        rows[i, sign, 1] = dummy + hi
    assert len(rows) == 6 * k and all(len(r) == 2 * k for r in rows.values())
    assert all(len(m) <= 2 for r in rows.values() for m in r)
    return rows


def det(a, prime):
    a = [row[:] for row in a]
    val = 1
    for i in range(len(a)):
        j = next((j for j in range(i, len(a)) if a[j][i]), None)
        if j is None:
            return 0
        if j != i:
            a[i], a[j] = a[j], a[i]
            val = -val
        val = val * a[i][i] % prime
        inv = pow(a[i][i], -1, prime)
        for row in a[i + 1 :]:
            mult = row[i] * inv % prime
            if mult:
                for j in range(i, len(row)):
                    row[j] = (row[j] - mult * a[i][j]) % prime
    return val


def cycle_controls():
    prime = 1000003
    for k in (2, 4, 6, 8):
        rows = dense(k)
        count = 0
        for weights in [list(range(1, k + 2)), [1 << i for i in range(k + 1)]]:
            x = [pow(2, w, prime) for w in weights]
            z = x[-1]
            evals = {
                idx: [prod(x[j] for j in m) % prime for m in row]
                for idx, row in rows.items()
            }
            for signs in product((-1, 0, 1), repeat=k):
                minor = [evals[i, s, h] for h in (0, 1) for i, s in enumerate(signs)]
                P, N = (
                    prod(x[i] for i, s in enumerate(signs) if s == h) for h in (1, -1)
                )
                expected = (z - 1) ** (2 * k - 1) * (z + k - 1) * (P - N)
                assert det(minor, prime) == expected % prime
                count += 1
        print("Cycle length", k, "dense determinants checked", count)


if __name__ == "__main__":
    for k in (1, 2, 3):
        cube_controls(k)
    minors()
    cycle_controls()
