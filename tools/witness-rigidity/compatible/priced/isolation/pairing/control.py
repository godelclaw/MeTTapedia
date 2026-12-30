"""Exhaustive rematching and deletion checks on a six-letter alphabet."""

from collections import defaultdict
from itertools import permutations, product


def bill(x, y):
    total = 0
    for (i, p), (j, q) in zip(x, y):
        if i != j:
            total -= 100
        elif p != q:
            total += (-1 - 10 * (p - q)) if i == 1 else (2 + 10 * (p - q))
    return total


def classify(x):
    tags = [-1] * len(x)
    lookup = [0, 0]
    for p in (0, 1):
        sites = [k for k, (_, q) in enumerate(x) if q == p]
        counts = [x.count((i, p)) for i in range(3)]
        candidates = []
        for mask in range(8):
            size = sum(t for i, t in enumerate(counts) if mask >> i & 1)
            if 2 * size <= len(sites):
                candidates.append((size, mask))
        size, mask = max(candidates)
        excess = len(sites) - 2 * size
        heavy = [i for i, t in enumerate(counts) if t and not mask >> i & 1]
        assert all(counts[i] >= excess for i in heavy)
        if excess:
            lookup[p] = heavy[0]
        for k in sites:
            i = x[k][0]
            if mask >> i & 1:
                tags[k] = 0
            elif excess and i == lookup[p]:
                excess -= 1
            else:
                tags[k] = 1
        assert not excess
    return tuple(tags), tuple(lookup)


def test(n):
    words = defaultdict(set)
    matches = 0
    for x in product(tuple(product(range(3), range(2))), repeat=n):
        tags, lookup = classify(x)
        left, right, rest = [[k for k in range(n) if tags[k] == b] for b in (0, 1, -1)]
        assert len(left) == len(right)
        assert all(lookup[x[k][1]] == x[k][0] for k in rest)
        leftovers = tuple(x[k][1] for k in rest)
        count = 0
        for perm in permutations(right):
            if any(x[s][1] != x[t][1] for s, t in zip(left, perm)):
                continue
            bins = []
            for s, t in zip(left, perm):
                i, p = x[s]
                j = x[t][0]
                assert i != j
                bins.append((i, j, None if 1 in (i, j) else p))
            words[tags, lookup, perm, tuple(bins), leftovers].add(x)
            count += 1
        assert count
        matches += count

    pairs = 0
    for group in words.values():
        for x, y in permutations(group, 2):
            assert bill(x, y) > 0
            pairs += 1

    def conflict_after_erasure(k):
        reduced = defaultdict(set)
        for key, group in words.items():
            bucket = reduced[key[:k] + key[k+1:]]
            if any(x != y and min(bill(x, y), bill(y, x)) <= 0
                   for x in group for y in bucket):
                return True
            bucket.update(group)
        return False

    failures = [conflict_after_erasure(k) for k in (1, 2, 3, 4)]
    print(n, 6**n, matches, len(words), pairs, failures)
    if n == 6:
        assert all(failures) and matches > 6**n and pairs > 0


if __name__ == "__main__":
    for length in range(7):
        test(length)
