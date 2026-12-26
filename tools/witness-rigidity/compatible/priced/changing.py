"""Independent finite controls for changing cuts. Standard Python 3.10+."""

from collections import Counter
from itertools import product, permutations

TRITS = range(3)
PATHS = [(a, b, c) for a, b, c in product(TRITS, repeat=3) if a != b != c]


def encode(word):
    return sum(1 << (3 * i + a) for i, a in enumerate(word))


def clauses():
    for v in range(3):
        at = 3 * v
        yield [(at + c, 1) for c in TRITS]
        for c in TRITS:
            yield [(at + c, 0), (at + (c + 1) % 3, 0)]
    for u, v in [(0, 1), (1, 2)]:
        for c in TRITS:
            yield [(3 * u + c, 0), (3 * v + c, 0)]


def holds(word):
    return all(any((word >> i) & 1 == b for i, b in clause) for clause in clauses())


def worlds():
    for a, b in product(TRITS, repeat=2):
        c = min((k for k in TRITS if k not in (a, b)), key=lambda k: (k - a) % 3)
        yield encode([a, c, b])


def row_sets():
    valid = set(map(encode, PATHS))
    assert {i for i in range(512) if holds(i)} == valid
    assert len(valid) == 12
    sample = list(worlds())
    assert len(set(sample)) == 9 and set(sample) <= valid
    assert not any(x ^ (1 << i) in valid for x in valid for i in range(9))
    histogram = Counter()
    families = set()
    for cut in range(512):
        if not (cut & 1) or cut & 64:
            continue
        served = set()
        # Enumerate even replacements that were never proper half-assignments.
        for value in range(512):
            if value & ~cut:
                continue
            subset = frozenset(i for i, x in enumerate(sample) if (x & ~cut) | value in valid)
            assert len(subset) <= 6
            histogram[len(subset)] += 1
            families.add(subset)
            served.update(subset)
        # One state with output depending on all right bits can cover everything.
        assert len(served) == 9
    assert sum(histogram.values()) == 2 * 3**7 and max(histogram) == 6
    print("path slots by coverage", sorted(histogram.items()))
    return families


def two_paths(families):
    # All pairs of crossing cuts and fixed words, modulo equality on test worlds.
    maximal = [a for a in families if not any(a < b for b in families)]
    rectangles = [set(product(a, b)) for a in maximal for b in maximal]
    assert max(map(len, rectangles)) == 36
    assert max(len(a | b) for a in rectangles for b in rectangles) < 81
    print("maximal local parts", len(maximal), "two-path rectangles", len(rectangles))


def hindsight():
    # Three roots and a distinct middle vertex on every pair. A different
    # order and a different first cut for each assignment are allowed.
    pairs = [(0, 1), (0, 2), (1, 2)]
    sample = []
    for x in product(TRITS, repeat=3):
        y = tuple(next(c for c in ((x[i]+1) % 3, (x[i]+2) % 3) if c != x[j])
                  for i, j in pairs)
        sample.append(x + y)
    masks = set()
    for order in permutations(range(6)):
        first = next(i for i, v in enumerate(order) if v < 3)
        masks.add(frozenset(order[:first+1]))
    assert len(masks) == 24
    best = 0
    for cut in masks:
        for word in product(TRITS, repeat=len(cut)):
            left = dict(zip(cut, word, strict=True))
            hits = 0
            for x in sample:
                y = [left.get(i, c) for i, c in enumerate(x)]
                hits += all(y[3+t] not in (y[i], y[j]) for t, (i,j) in enumerate(pairs))
            best = max(best, hits)
    assert best <= 18
    print("orders", 720, "distinct first marked cuts", len(masks), "best coverage", best, "/ 27")


if __name__ == "__main__":
    two_paths(row_sets())
    hindsight()
    assert 4**6 * 5**48 < 6**48
    assert 4**6 * 5**45 >= 6**45
    print("union estimate at degrees 48 and 45 checked")
