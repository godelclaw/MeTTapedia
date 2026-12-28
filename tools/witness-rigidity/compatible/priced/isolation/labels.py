"""Exhaustive deletion tests for affine labels on the three-dimensional cube."""

from itertools import combinations_with_replacement, product
from operator import xor


def cube(q, add):
    maps = []
    for c, a, b, d in product(range(q), repeat=4):
        labels = []
        for x in range(8):
            v = c
            for i, t in enumerate((a, b, d)):
                if x & (1 << i):
                    v = add(v, t)
            labels.append(v)
        maps.append(labels)
    return maps


def losses(q, maps):
    # Store every inverse image as an eight-bit subset.
    fibers = [[sum(1 << x for x, y in enumerate(g) if y == a)
               for a in range(q)] for g in maps]
    total = 0
    worst = 0
    failed = []
    for s in range(256):
        counts = [0] * q
        masks = []
        for f in fibers:
            bad = 0
            for a, fiber in enumerate(f):
                # Deleting d fails precisely when every hit belongs to {d}.
                hit = s & fiber
                doomed = s if not hit else hit if hit.bit_count() == 1 else 0
                counts[a] += doomed.bit_count()
                bad |= doomed
                total += 1
            masks.append(bad)
        assert max(counts) <= (q - 1) * len(maps)
        assert sum(x.bit_count() for x in masks) <= q * (q - 1) * len(maps)
        worst = max(worst, min(x.bit_count() for x in masks))
        failed.append(masks)
    return total, worst, failed


def binary_pairs(failed):
    count = worst = 0
    for a, b in combinations_with_replacement(failed, 2):
        bad = [(x | y).bit_count() for x, y in zip(a, b)]
        assert sum(bad) <= 4 * len(bad)
        worst = max(worst, min(bad))
        count += 1
    assert worst == 4
    blockers = [failed[3 << i] for i in (0, 2, 4, 6)]
    assert all(a | b | c | d == 255 for a, b, c, d in zip(*blockers))
    print(count, "binary pairs, worst guaranteed loss", worst)


def main():
    for q, op in [(2, xor), (3, None), (4, None), (4, xor)]:
        maps = cube(q, op or (lambda x, y: (x + y) % q))
        total, worst, failed = losses(q, maps)
        print(q, "xor" if op else "cyclic", total, "tests, worst single loss", worst)
        if q == 2:
            binary_pairs(failed)
    # Uniform single-site marginals alone allow a constant labeling at every seed.
    correlated = [[a] * 8 for a in (0, 1)]
    assert all(sorted(g[y] for g in correlated) == [0, 1] for y in range(8))
    assert all(len(set(g)) == 1 for g in correlated)


if __name__ == "__main__":
    main()
