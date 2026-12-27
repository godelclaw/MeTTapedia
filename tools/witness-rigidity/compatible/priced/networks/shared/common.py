"""Direct checks of public certificates, weighted expansions and box statistics."""

from collections import defaultdict
from functools import reduce
from itertools import product
from math import prod
from operator import and_

from simultaneous import rank


def profiles(k, m):
    letters = range(1 << m)
    seen = defaultdict(set)
    full = len(letters) - 1
    for x in product(letters, repeat=k):
        common = reduce(and_, x)
        hits = [b for b in range(m) if common >> b & 1]
        assert bool(common) == bool(hits)
        # Disjoint label from the earliest success or failure of every item.
        cutoff = hits[0] if hits else m
        first = tuple(
            next(i for i, v in enumerate(x) if not v >> j & 1) for j in range(cutoff)
        )
        seen[cutoff, first].add(x)
        coefficients = [
            (-1) ** s.bit_count() * prod(v & s == s for v in x) for s in letters
        ]
        assert sum(coefficients) == (not common)
        assert -sum(coefficients[1:]) == bool(common)
    for points in seen.values():
        assert points == set(product(*map(set, zip(*points))))
    assert sum(i == m for i, _ in seen) == k**m
    assert sum(i < m for i, _ in seen) == sum(k**j for j in range(m))

    def fool(samples, answer):
        for x in samples:
            assert bool(reduce(and_, x)) == answer
            for y in samples:
                if x != y:
                    assert any(
                        bool(reduce(and_, z)) != answer for z in product(*zip(x, y))
                    )

    fool([(1 << b,) * k for b in range(m)], True)
    fool(
        [
            tuple(sum(1 << b for b in range(m) if f[b] != i) for i in range(k))
            for f in product(range(k), repeat=m)
        ],
        False,
    )
    for i in range(k):
        for j in range(i):

            def cell(a, b):
                return bool(
                    reduce(
                        and_, (a if p == i else b if p == j else full for p in range(k))
                    )
                )

            mat = [[int(cell(a, b)) for b in letters] for a in letters]
            for p in (0, 2, 3, 5):
                assert rank(mat, p) == full
                assert rank([[1 - x for x in row] for row in mat], p) == full + 1


def box_counts(k):
    # For two items, every nonempty box has one of 15 possible sides per player.
    sides = [tuple(j for j in range(4) if mask >> j & 1) for mask in range(1, 16)]
    disc = 0
    best = [0, 0]
    pure = [0, 0]
    for box in product(sides, repeat=k):
        v = prod(map(len, box))
        yes = sum(bool(reduce(and_, x)) for x in product(*box))
        both = prod(3 in s for s in box)
        assert (
            yes
            == sum(prod(sum(bool(x & b) for x in s) for s in box) for b in [1, 2])
            - both
        )
        disc = max(disc, abs(v - 2 * yes))
        for b, errors in enumerate((yes, v - yes)):
            if not errors:
                pure[b] = max(pure[b], v)
            if 8 * errors <= v:
                best[b] = max(best[b], v)
    return disc, pure, best


if __name__ == "__main__":
    for k, m in product(range(2, 5), range(1, 4)):
        profiles(k, m)
    print("Nine profiles passed")
    for k, expected in enumerate(
        [(5, [4, 4], [4, 4]), (34, [16, 8], [36, 8]), (194, [64, 16], [256, 16])], 2
    ):
        result = box_counts(k)
        assert result == expected
        print(k, 15**k, result)
