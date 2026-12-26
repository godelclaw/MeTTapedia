"""Ranks for elementary symmetric polynomials multiplied by power sums. Python 3.10+."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product


def rank(rows, p):
    pivots = {}
    for raw in rows:
        row = {
            j: (x % p if p else Fraction(x))
            for j, x in raw.items()
            if (x % p if p else x)
        }
        while row:
            i = min(row)
            a = row[i]
            if i not in pivots:
                inv = pow(a, -1, p) if p else 1 / a
                pivots[i] = {j: x * inv % p if p else x * inv for j, x in row.items()}
                break
            for j, x in pivots[i].items():
                v = row.get(j, 0) - a * x
                if p:
                    v %= p
                if v:
                    row[j] = v
                else:
                    row.pop(j, None)
    return len(pivots)


def product_cut(n, k, r, a):
    # Literal expansion of e_k times p_r in commuting indeterminates.
    rows = defaultdict(Counter)
    for subset in combinations(range(n), k):
        for i in range(n):
            power = [int(j in subset) + r * int(j == i) for j in range(n)]
            rows[tuple(power[:a])][tuple(power[a:])] += 1
    return rows.values()


def cut_rank(n, k, r, a, p):
    if a == 0 or a == n:
        return 1
    b = n - a
    if r == 1 and k == 1:
        return 2 + int(p != 2)
    return 2 * (min(k, a) - max(0, k - b) + 1) - int(r == 1 and k > 0) * (
        (a >= k) + (b >= k)
    )


def width(n, k, r, p):
    if n == 1:
        return 1
    if r > 1 or k == 0:
        return 2 * (1 + min(k, n - k))
    if k == 1:
        return 2 + int(p != 2)
    return min(2 * k, n, 2 * (n - k + 1))


def prefixes():
    count = 0
    fields = (0, 2, 3, 5, 7)
    for n in range(1, 9):
        for k, r in product(range(n + 1), range(1, 6)):
            widths = {p: 0 for p in fields}
            for a in range(n + 1):
                rows = product_cut(n, k, r, a)
                for p in fields:
                    v = rank(rows, p)
                    assert v == cut_rank(n, k, r, a, p), (n, k, r, a, p, v)
                    if 0 < a < n:
                        cap = 2 * min(a, n - a) + (1 if r == 1 and k >= 2 else 2)
                        assert v == min(width(n, k, r, p), cap)
                    widths[p] = max(widths[p], v)
                    count += 1
            assert widths == {p: width(n, k, r, p) for p in fields}
    print(count, "elementary times power sum cuts checked")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for verification")
    prefixes()
