"""Direct cube census and independent verification of extremal configurations."""

from functools import lru_cache
from itertools import combinations
from math import comb
import sympy as sp


def census(d):
    n = 2**d

    @lru_cache(maxsize=None)
    def det(cols):
        # Laplace expansion on the top bit. Lower bits are enough for
        # the recursive minor. The omitted columns retain their order.
        if not cols:
            return 1
        high = 1 << (len(cols) - 1)
        low = tuple(x & (high - 1) for x in cols)
        return sum(
            (-1) ** i * det(low[:i] + low[i + 1 :])
            for i, x in enumerate(cols)
            if x & high
        )

    good = {p for p in combinations(range(1, n), d) if det(p)}

    def ok(p):
        return tuple(sorted(x ^ p[0] for x in p[1:])) in good

    def add(p, x):
        return all(ok(q + (x,)) for q in combinations(p, d))

    counts = [0] * (2 * d + 2)
    witness = {}

    def walk(p):
        k = len(p)
        counts[k] += 1
        witness.setdefault(k, p)
        for x in range(p[-1] + 1, n):
            if add(p, x):
                walk(p + (x,))

    for p in good:
        walk((0,) + p)
    assert len(good) <= comb(n - 1, d)
    assert all(n * counts[k] % k == 0 for k in range(d + 1, 2 * d + 2))
    ans = [n * counts[k] // k for k in range(d + 1, 2 * d + 2)]
    print(d, ans, witness[max(witness)], flush=True)
    return ans


def verify(a, n, rows):
    assert len(rows) == a - 1
    B = sp.Matrix([[1] * n] + [[(row >> j) & 1 for j in range(n)] for row in rows])
    assert all(B[:, c].det() != 0 for c in combinations(range(n), a))
    print("verified", a, n, comb(n, a), "nonzero minors")


def controls():
    counts = [
        [1, 0],
        [4, 1, 0],
        [58, 8, 0, 0],
        [3008, 1088, 0, 0, 0],
        [556192, 309056, 0, 0, 0, 0],
    ]
    for d, expected in enumerate(counts, 1):
        assert census(d) == expected
    verify(7, 9, [480, 408, 388, 323, 274, 84])
    verify(8, 10, [960, 816, 680, 582, 533, 387, 165])
    verify(9, 12, [4032, 3888, 3240, 2708, 2162, 1574, 308, 163])

    # The characteristic condition in the diagonal argument is essential.
    # In characteristic two the two disjoint singleton indicators differ
    # by the all-ones vector, in a subspace of dimension just one.
    S = sp.eye(2)
    W = sp.ones(2, 1)
    assert W.rank() == 1 and (S[:, 0] - S[:, 1]) % 2 == W
    assert all(S[:, i] % 2 != W and S[:, i] % 2 != sp.zeros(2, 1) for i in range(2))
    for k in range(1, 9):
        S = sp.eye(k)
        ones = sp.ones(k, 1)
        cols = [
            ones + sum((S[:, j] - S[:, l] for l in range(k)), sp.zeros(k, 1))
            for j in range(k)
        ]
        assert sp.Matrix.hstack(*cols) == k * S

    # Full rank under every single deletion in the all-constant case.
    for r in range(2, 9):
        B = sp.Matrix(
            [[1] * (r + 1)]
            + [[int(j == i or j == r - 1) for j in range(r + 1)] for i in range(r - 1)]
        )
        h = sp.Matrix([1] * (r - 1) + [-1, 2 - r])
        assert B * h == sp.zeros(r, 1)
        assert all(B[:, c].det() != 0 for c in combinations(range(r + 1), r)) == (
            r >= 3
        )


if __name__ == "__main__":
    controls()
