"""Exact parity contrasts for branching verifiers and block examples."""

from itertools import combinations_with_replacement, product
from math import prod


def sign(x):
    return (-1) ** x.bit_count()


def branching():
    # A true leaf records its trace. All other leaves contribute zero.
    tables = set()
    for i in range(3):
        others = [j for j in range(3) if j != i]
        for j, k in product(others, repeat=2):
            for mask in range(16):
                row = []
                for x in range(8):
                    branch = (x >> i) & 1
                    h = (j, k)[branch]
                    index = 2 * branch + ((x >> h) & 1)
                    trace = (1 << i) | (1 << h)
                    row.append(trace if (mask >> index) & 1 else 0)
                tables.add(tuple(row))
    return sorted(tables)


def all_pairs():
    seen = 0
    exposed = 0
    for a, b in combinations_with_replacement(branching(), 2):
        levels = set()
        bias = joint = 0
        for x, (s, t) in enumerate(zip(a, b)):
            count = bool(s) + bool(t)
            if count:
                levels.add(count)
                bias += sign(x)
            joint += 2 * sign(x) * ((s | t) == 7)
        assert joint == -2 * bias
        if bias:
            assert levels == {1, 2}
            exposed += 1
        seen += 1
    print(f"{seen} pairs, {exposed} with different acceptance rates")


def signed():
    # Three named checks, one reading selected by the outcome of another.
    def terms(x):
        j = 1 if x & 1 else 2
        return [(1 | (1 << j), 2 if (x >> j) & 1 else -3),
                (6, -1 if x & 2 else 1 + (x >> 2)),
                (1, -2 if x & 1 else 0)]

    sums = {}
    for k in range(7):
        raw = total = 0
        for x in range(8):
            row = terms(x)
            raw += sign(x) * sum(v for _, v in row) ** k
            for selection in product(row, repeat=k):
                union = 0
                for m, _ in selection:
                    union |= m
                if union == 7:
                    total += sign(x) * prod(v for _, v in selection)
        assert raw == total
        sums[k] = raw
    assert sums[1] == 0 and sums[2] != 0
    print("Signed differences of unnormalized moments", sums)


def blocks():
    for r, s in product(range(1, 5), repeat=2):
        block = (1 << r) - 1
        levels = set()
        bias = 0
        for x in range(1 << (r * s)):
            count = sum(sign((x >> (r * j)) & block) == -1 for j in range(s))
            levels.add(count)
            bias += sign(x) * (count > 0)
        assert levels == set(range(s + 1))
        assert bias == -(1 << ((r - 1) * s))
    print("All 16 parity-block dimensions checked")


def control():
    # A false trace claim on one successful input breaks the bound.
    acceptance = [x == 0 for x in range(8)]
    assert sum(sign(x) * v for x, v in enumerate(acceptance)) == 1
    assert 0 & 3 == 4 & 3 and acceptance[0] != acceptance[4]


if __name__ == "__main__":
    all_pairs()
    signed()
    blocks()
    control()
