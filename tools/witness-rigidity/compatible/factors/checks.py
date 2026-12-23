"""Direct additive contexts, maximal subspaces and the two-point test."""
from itertools import combinations, product


def plane():
    # Index a pair by 3x + y. Masks are subsets of the plane.
    def add(a, b):
        return 3 * ((a // 3 + b // 3) % 3) + (a + b) % 3

    masks = range(512)
    points = [[a for a in range(9) if (s >> a) & 1] for s in masks]
    translate = [[sum(1 << add(a, c) for c in points[s])
                  for s in masks] for a in range(9)]
    sums = [[0] * len(masks) for _ in masks]
    for s in masks:
        if s:
            a = points[s][0]
            prev = sums[s ^ (1 << a)]
            sums[s] = [prev[c] | translate[a][c] for c in masks]
    spaces = [c for c in masks if c & 1 and sums[c][c] == c]
    assert len(spaces) == 6

    def collisions(a, contexts):
        return {(x, y) for x, y in combinations(points[a], 2)
                if any(translate[x][c] & translate[y][c] for c in contexts)}

    profiles = admissible = full = 0
    for a, b in product(masks, repeat=2):
        if a & b:
            continue
        profiles += 1
        sa, sb = sums[a], sums[b]
        contexts = [c for c in masks if not sa[c] & sb[c]]
        admissible += len(contexts)
        safe = [c for c in spaces if c in contexts]
        maximal = [c for c in safe if not any(c != d and c & d == c for d in safe)]
        edges = collisions(a, contexts)
        assert edges == collisions(a, maximal)
        pair_test = {(x, y) for x, y in combinations(points[a], 2)
                     if not (sa[(1 << x) | (1 << y)] & sb[(1 << x) | (1 << y)])}
        assert edges == pair_test
        if not edges:
            full += 1
            assert all(len(points[sa[c]]) == len(points[a]) * len(points[c])
                       for c in contexts)
    assert profiles == 3 ** 9
    print(profiles, "profiles,", admissible, "compatible contexts,", full, "fully recoverable")

    def mask(s):
        return sum(1 << i for i in s)

    for positive, expected in [([1, 3, 4, 5], set()),
                               ([1, 2, 3, 6], set(product([1, 2], [3, 6])))]:
        a = mask(positive)
        cs = [c for c in masks if not sums[a][c] & c]  # negative set is {0}
        assert collisions(a, cs) == expected
        print(positive, "collision edges", sorted(expected),
              "minimum expansion", min(len(points[sums[a][c]]) / len(points[c])
                                        for c in cs if c))


def five():
    # No nonzero safe subspace, yet the two-point context loses 0 versus 1.
    a, b, c = {0, 1}, {3}, {0, 1}
    ac = [(x + y) % 5 for x, y in product(a, c)]
    bc = {(x + y) % 5 for x, y in product(b, c)}
    assert len(set(ac)) < len(ac) and set(ac).isdisjoint(bc)


if __name__ == "__main__":
    plane()
    five()
