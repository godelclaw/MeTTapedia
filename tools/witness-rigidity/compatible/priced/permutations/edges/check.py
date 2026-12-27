"""Direct tests of transition cost, including a tight example with extra states."""

from itertools import combinations, combinations_with_replacement, product
from math import comb


def rank(x):
    """Two by two matrices, row major, over the binary field."""
    a, b, c, d = (x >> i & 1 for i in range(4))
    return 2 if a * d != b * c else int(x != 0)


def matrices():
    units = [m for m in range(16) if rank(m) == 1]
    # Every state in a two-state representation of an independent pair
    # is a different nonzero linear combination of the pair.
    count = 0
    for a, b in product(range(16), repeat=2):
        pencil = (a, b, a ^ b)
        d = min(map(rank, pencil))
        if not d:
            continue
        count += 1
        for u, v in combinations(pencil, 2):
            assert rank(u) + rank(v) >= 2 * d
        for u, v in combinations(units, 2):
            if {a, b} <= {u, v, u ^ v}:
                assert d == 1
    assert count == 210
    a, b = 9, 14
    assert min(map(rank, [a, b, a ^ b])) == 2
    assert a == 1 ^ 8 and b == 1 ^ 15 and {1, 8, 15} <= set(units)
    print(
        "Independent pairs",
        count,
        "two states need four edges for (9,14), three states use three",
    )


def degrees():
    # The cheapest degree profile subject only to the deletion conditions.
    cases = 0
    for m in range(1, 8):
        for r in range(1, m + 1):
            for d in range(1, 8):
                least = min(
                    sum(v)
                    for v in combinations_with_replacement(range(d + 1), m)
                    if sum(v[: m - r + 1]) >= d
                )
                assert least == d + (r - 1) * ((d - 1) // (m - r + 1) + 1)
                cases += 1
    print("Exact degree relaxations", cases)


def permutations():
    checks = 0
    for n in range(1, 7):
        letters = range(n)
        total = 0
        for k in letters:
            past = list(combinations(letters, k))
            for s in past:
                rest = [t for t in letters if t not in s]
                total += len(rest)
                for j, y in enumerate(rest):
                    suffix = rest.copy()
                    suffix[0], suffix[j] = suffix[j], suffix[0]
                    for u, x in product(past, rest):
                        w = (*u, x, *suffix[1:])
                        assert (len(set(w)) == n) == (s == u and x == y)
                        checks += 1
            assert len(past) == comb(n, k)
        assert total == n * 2 ** (n - 1)
    print("Selected entries on permutation support", checks)


if __name__ == "__main__":
    matrices()
    degrees()
    permutations()
