"""Direct optimization before and after signed substitutions on three bits."""

from functools import cache
from itertools import product


@cache
def pairs(f):
    n = len(f).bit_length() - 1
    splits = []
    for i in range(n):
        low = tuple(f[x & ~(1 << i)] for x in range(len(f)))
        high = tuple(f[x | (1 << i)] for x in range(len(f)))
        if low != high:
            splits.append(frozenset((low, high)))
    return splits


@cache
def optimum(f):
    def grow(bank):
        for g in bank:
            branches = pairs(g)
            if branches and not any(s <= bank for s in branches):
                return min(grow(bank | s) for s in branches)
        return len(bank)
    return grow(frozenset((f,)))


def main():
    # +/-1, +/-2 refer to the two sources. 0 and 3 are constants.
    tried = [0, 0]
    for taps in product(range(-2, 4), repeat=3):
        m = [abs(j) for j in taps]
        b = sum(m.count(i) >= 2 for i in (1, 2))

        def literal(x, j):
            if j in (0, 3):
                return int(j == 3)
            return (x >> (abs(j)-1)) & 1 ^ (j < 0)

        words = [sum(literal(x, j) << k for k, j in enumerate(taps)) for x in range(4)]
        for f in product(range(2), repeat=8):
            projected = tuple(f[y] for y in words)
            assert optimum(projected) <= (optimum(f)-1) * 2**b + 1
            tried[b] += 1
    print("no duplicated site, one duplicated site", *tried)


if __name__ == "__main__":
    main()
