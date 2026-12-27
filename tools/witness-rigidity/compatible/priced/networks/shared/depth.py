"""Exact depths for two items by recursion over all local questions."""

from functools import lru_cache, reduce
from itertools import product
from math import prod
from operator import and_


def splits(mask):
    # Break complement symmetry by leaving the lowest letter on one side.
    rest = mask & (mask - 1)
    sub = rest
    while sub:
        yield sub, mask ^ sub
        sub = (sub - 1) & rest


@lru_cache(None)
def depth(box):
    # Letters 0,1,2,3 are empty, first, second, full.
    total = prod(a.bit_count() for a in box)
    yes = sum(prod((a & b).bit_count() for a in box) for b in (10, 12)) - int(
        all(a & 8 for a in box)
    )
    if yes == 0 or yes == total:
        return 0

    def child(i, s):
        return depth(tuple(sorted(box[:i] + box[i + 1 :] + (s,))))

    return 1 + min(
        max(child(i, s), child(i, t)) for i, a in enumerate(box) for s, t in splits(a)
    )


def protocol(x):
    for i, a in enumerate(x):
        if a == 3:
            continue
        if not a:
            return False, i + 3
        # The first item needs only one further bit to identify.
        extra = 1 if a == 1 else 2
        for j in range(i + 1, len(x)):
            if not (a & x[j]):
                return False, extra + j + 1
        return True, extra + len(x)
    return True, len(x)


if __name__ == "__main__":
    for m in range(1, 16):
        assert len(list(splits(m))) == 2 ** (m.bit_count() - 1) - 1
    for k in range(1, 7):
        d = depth((15,) * k)
        assert d == (1 if k == 1 else 3 if k == 2 else k + 2)
        worst = 0
        for x in product(range(4), repeat=k):
            answer, cost = protocol(x)
            assert answer == bool(reduce(and_, x))
            worst = max(worst, cost)
        assert worst == k + 2
        print("Players, optimal, protocol", k, d, worst)
