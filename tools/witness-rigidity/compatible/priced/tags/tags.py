"""Direct threshold tests for partitions of a finite compatibility table."""

from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import prod


@lru_cache(maxsize=8192)
def optimum(responses):
    """Minimum suboffer with the same union for each offer, including empty."""
    unions = [0]
    costs = [0]
    for response in responses:
        unions += [x | response for x in unions]
    for offer, union in enumerate(unions[1:], 1):
        need = offer.bit_count()
        bits = offer
        while bits:
            top = bits & -bits
            bits ^= top
            smaller = offer ^ top
            if unions[smaller] == union:
                need = min(need, costs[smaller])
        costs.append(need)
    return max(costs)


def width(rows, prices, palette):
    # A row serves (column,budget) when some price comparison succeeds.
    shift = max(rows, default=0).bit_length()
    responses = []
    for row, p in zip(rows, prices, strict=True):
        responses.append(
            sum(row << (shift * j) for j, b in enumerate(palette) if p <= b)
        )
    return optimum(tuple(sorted(set(responses) - {0})))


def best(rows, palette):
    return max(width(rows, p, palette) for p in product(palette, repeat=len(rows)))


def ordered(rows, d):
    return best(rows, tuple(range(d)))


def rank(rows, prime):
    """Eliminate rows modulo the given prime."""
    basis = {}
    n = max(rows, default=0).bit_length()
    for mask in rows:
        v = [(mask >> j) & 1 for j in range(n)]
        for j in range(n):
            if not v[j]:
                continue
            if j not in basis:
                basis[j] = [(x * pow(v[j], -1, prime)) % prime for x in v]
                break
            v = [(x - v[j] * y) % prime for x, y in zip(v, basis[j], strict=True)]
    return len(basis)


def split(rows, tags):
    return [tuple(r & t for r in rows) for t in tags]


def distinct(rows):
    return len(set(rows) - {0})


def independent():
    rows = (3, 1)
    groups = split(rows, (1, 2))
    assert rank(rows, 3) == sum(rank(g, 3) for g in groups) == 2
    assert ordered(rows, 1) == 1 < sum(ordered(g, 1) for g in groups)
    # J-I on two triples. Share the third row across both groups.
    rows = (3, 5, 3 << 3, 5 << 3, 6 | (6 << 3))
    groups = split(rows, (7, 7 << 3))
    assert ordered(rows, 1) == sum(ordered(g, 1) for g in groups) == 4
    assert rank(rows, 3) == 5 < sum(rank(g, 3) for g in groups) == 6
    assert rank(rows, 2) == sum(rank(g, 2) for g in groups) == 4


def antichain(k):
    return tuple(frozenset({i}) for i in range(k))


def census():
    two = antichain(2)
    diamond = (frozenset(), *two, frozenset({0, 1}))
    total = pinned = loss = 0
    for rows in combinations_with_replacement(range(8), 4):
        total += 1
        groups = split(rows, (3, 4))
        d = distinct(rows)
        counts = list(map(distinct, groups))
        assert d + 1 <= prod(e + 1 for e in counts)
        pins = all(set(g) - {0} <= set(rows) for g in groups)
        pinned += pins
        if pins:
            assert sum(counts) <= d
            assert (sum(counts) == d) == all((r & 3) == 0 or (r & 4) == 0 for r in rows)
        for prime in (2, 3, 5):
            direct = rank(rows, prime)
            pieces = sum(rank(g, prime) for g in groups)
            assert direct <= pieces
            closed = all(rank(rows + g, prime) == direct for g in groups)
            assert (direct == pieces) == closed
            assert not pins or closed
        for palette, factor in [
            ((0,), 1),
            ((0, 1), 1),
            ((0, 1, 2, 3), 1),
            (two, 2),
            (diamond, 2),
        ]:
            direct = best(rows, palette)
            pieces = sum(best(g, palette) for g in groups)
            assert direct <= pieces
            if pins:
                assert pieces <= factor * direct
                loss += pieces > direct
    print(
        f"{total} tables, {pinned} closed under nonempty restrictions, {loss} strict losses for optimized prices on closed tables"
    )


def chains(m, k):
    blocks = tuple(((1 << (k + 1)) - 1) << (i * (k + 1)) for i in range(m))
    rows = tuple(
        sum(((2 << j) - 1) << (i * (k + 1)) for i in range(m)) for j in range(k + 1)
    )
    groups = split(rows, blocks)
    table = rows + sum(groups, ())
    costs = list(range(k + 1)) + [2 * k + 1 - j for j in range(k + 1)] * m
    palette = range(2 * k + 2)
    assert width(table, costs, palette) == k + m
    assert all(width(g, costs, palette) == k + 1 for g in split(table, blocks))
    assert all(rank(table, p) == m * (k + 1) for p in (2, 3, 5))
    if m == 2 and k <= 2:
        for d in range(1, k + 2):
            assert ordered(table, d) == m * min(k + 1, d)


def stars(m, a):
    # a-1 universal rows, one row on each single column.
    rows = ((1 << m) - 1,) * (a - 1) + tuple(1 << i for i in range(m))
    palette = antichain(a)
    assert best(rows, palette) == a - 1 + m
    assert all(best(g, palette) == a for g in split(rows, rows[a - 1 :]))


if __name__ == "__main__":
    independent()
    census()
    for m in range(1, 4):
        for k in range(4):
            chains(m, k)
        for a in range(1, 5):
            stars(m, a)
    print("Both rank controls, 12 chains and 12 stars checked.")
