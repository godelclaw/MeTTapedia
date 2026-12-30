"""Optimize over stopping and branching independently of the triangular test."""

from functools import lru_cache
from itertools import permutations, product


def centered(words, x, mask):
    result = 0
    for order in permutations(i for i in range(3) if mask & (1 << i)):
        live = set(words)
        splits = 0
        for i in order:
            new = {y for y in live if (x ^ y) & (1 << i) == 0}
            splits += new != live
            live = new
        result = max(result, splits)
    return result


def worst(words, cost):
    # A repeated query is forced and leaves both the mask and live set fixed.
    @lru_cache(None)
    def visit(mask, live):
        if not live:
            return 0
        stop = max(8 >> cost[x][mask] for x in live)
        for bit in (1, 2, 4):
            if bit & mask:
                continue
            left = tuple(x for x in live if not (x & bit))
            right = tuple(x for x in live if x & bit)
            stop = max(stop, visit(mask | bit, left) + visit(mask | bit, right))
        return stop

    return visit(0, words)


def main():
    full = tuple(mask.bit_count() for mask in range(8))
    stationary = list(product(*(range(n + 1) for n in full)))
    common = local = valid = 0
    for p in range(1, 256):
        words = tuple(x for x in range(8) if p & (1 << x))
        dim = {x: tuple(centered(words, x, m) for m in range(8)) for x in words}
        assert worst(words, dim) == 8
        threshold = tuple(max(dim[x][m] for x in words) for m in range(8))
        for schedule in stationary:
            predicts = all(a <= b for a, b in zip(threshold, schedule))
            assert predicts == (worst(words, dict.fromkeys(words, schedule)) <= 8)
            common += 1
            valid += predicts
        for x in words:
            for m, n in enumerate(full):
                for price in range(n):
                    cost = dict.fromkeys(words, full)
                    cost[x] = full[:m] + (price,) + full[m+1:]
                    assert (worst(words, cost) <= 8) == (price >= dim[x][m])
                    local += 1
    print(common, "common schedules,", valid, "valid,", local, "centered perturbations")

    # Last coordinate is AND of the first two. Every projection is
    # determined by at most two of its own coordinates.
    words = (0, 1, 2, 7)
    assert centered(words, 0, 7) == 3
    assert worst(words, dict.fromkeys(words, full[:-1]+(2,))) == 10
    print("Nonlinear dependency has maximum Kraft sum 10/8")


if __name__ == "__main__":
    main()
