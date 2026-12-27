"""Checks of the subset test via permutations, complementary minors and exact ranks."""

from itertools import combinations, permutations
from math import comb, factorial, gcd, prod
from fractions import Fraction
from random import Random
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "packing" / "transfer"))
from fields import rank  # noqa: E402
from packing import sign  # noqa: E402


def determinant(mat):
    """Integer elimination with exact divisions."""
    a = list(map(list, mat))
    n = len(a)
    s = prev = 1
    for i in range(n):
        if not a[i][i]:
            p = next((k for k in range(i + 1, n) if a[k][i]), None)
            if p is None:
                return 0
            a[i], a[p] = a[p], a[i]
            s = -s
        x = a[i][i]
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                a[j][k], r = divmod(a[j][k] * x - a[j][i] * a[i][k], prev)
                assert not r
        prev = x
    return s * prev


def permanent(b, cols):
    """Expand on the next row, skipping zero entries."""
    if not cols:
        return 1
    row = b[len(b) - len(cols)]
    return sum(
        row[j] * permanent(b, cols[:k] + cols[k + 1 :])
        for k, j in enumerate(cols)
        if row[j]
    )


def direct(n, t, u):
    """Use the defining sum, without factoring any matrix."""
    ids = {c: i for i, c in enumerate(combinations(range(n), t))}
    a = [[0] * len(ids) for _ in ids]
    for p in permutations(range(n)):
        i, j = ids.get(p[:t]), ids.get(p[t : 2 * t])
        if i is not None and j is not None:
            a[i][j] += (
                1 if u is None else sign(p) * prod(u[k][v] for k, v in enumerate(p))
            )
    return a


def paired(n, t, u=None, b=None):
    """Compute each cell by its complementary minor."""
    ids = list(combinations(range(n), t))
    ans = [[0] * len(ids) for _ in ids]
    cache = {}
    for i, I in enumerate(ids):
        for j, J in enumerate(ids):
            if set(I) & set(J):
                continue
            R = tuple(sorted(set(range(n)).difference(I, J)))
            if R not in cache:
                if u is None:
                    cache[R] = factorial(len(R)) if b is None else permanent(b, R)
                else:
                    cache[R] = determinant([[row[v] for v in R] for row in u[2 * t :]])
            v = cache[R]
            if u is not None:
                v *= sign(I + J + R) * prod(u[k][x] for k, x in enumerate(I + J))
            ans[i][j] = v
    return ans


def compare():
    rng = Random(58)
    count = 0
    for n in range(9):
        for t in range(n // 2 + 1):
            s = paired(n, t)
            assert direct(n, t, None) == s
            assert rank(s, 101) == comb(n, t)
            for p in (2, 3, 5, 7):
                good = factorial(n - 2 * t) % p and all(
                    comb(n - t - j, t - j) % p for j in range(t + 1)
                )
                assert (rank(s, p) == comb(n, t)) == bool(good)
            for case in range(4):
                u = [[rng.randint(-3, 4) for _ in range(n)] for _ in range(n)]
                if case == 0 and n:
                    u[-1] = [0] * n
                if case == 1 and n - 2 * t >= 2:
                    u[-1] = u[-2].copy()
                a = paired(n, t, u)
                assert direct(n, t, u) == a
                for p in (2, 3, 5, 7, 101):
                    assert rank(a, p) <= comb(2 * t, t)
                if (case == 0 and n) or (case == 1 and n - 2 * t >= 2):
                    assert not any(map(any, a))
                count += 1
    print(count, "single masks and 25 sign tests agree on all entries")


# ChihweiLHBird, finding 754590baa72c on OpenGoat 81e1b7305f6e.
SEEDS = {
    10: (3, 30785283190357864071765000660, 220605404314515056141972646),
    12: (2, 59987822556892072928626401398, 31387128258693963710499646941),
}


def decode(n, q, x):
    def digit():
        nonlocal x
        x, r = divmod(x, q)
        return r - (q == 3)

    b = [[digit() for _ in range(n)] for _ in range(n - 4)]
    assert not x
    return b


def check_published():
    for n, (q, *seeds) in SEEDS.items():
        g = 0
        for z in seeds:
            b = decode(n, q, z)
            m = paired(n, 2, b=b)
            g = gcd(g, determinant(m))
            r = rank(m, 3)
            assert r == comb(n, 2) - (n - 4)
            vectors = [
                [row[i] * row[j] for i, j in combinations(range(n), 2)] for row in b
            ]
            assert rank(vectors, 3) == n - 4
            assert all(
                sum(x * y for x, y in zip(row, v)) % 3 == 0
                for row in m
                for v in vectors
            )
        assert g == {10: 2**71 * 3**7, 12: 2**117 * 3**12}[n]
        print(n, "gcd", g, "rank mod 3", r, "independent null vectors", n - 4)


def ratios():
    tight = []
    for n in range(301):
        i = (n + 2) // 5
        a = [Fraction(comb(n, t), comb(2 * t, t)) for t in range(n // 2 + 1)]
        assert max(a) == a[i]
        lower = Fraction(16, 25) * Fraction(5, 4) ** n
        assert lower <= a[i]
        if a[i] == lower:
            tight.append(n)
        if n in (5, 10, 12, 15, 20, 50, 100):
            print("n, optimal t, ceiling", n, i, -(-a[i].numerator // a[i].denominator))
    assert tight == [2]


if __name__ == "__main__":
    compare()
    check_published()
    ratios()
