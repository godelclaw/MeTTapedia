"""Enumerate exact covers independently of the five-pool proof."""
from collections import Counter
from itertools import product
from math import prod

INTERSECTIONS = [[1, 1, 1], [2, 3, 10], [3, 5, 10]]
A, B = "123", "bcd"
PRICES = dict(zip(A+B, (1, 5, 6, 2, 3, 7)))
POOL = list(product(A, B))
WORDS = list(product(POOL, repeat=3))
TILES = list(product(A+B, repeat=3))
SLACK = {"223": 16, "233": 49, "23d": 35, "2cc": 15, "333": 43,
         "33d": 56, "3cc": 12, "3dd": 49, "bdd": 14, "ccc": 27}
SIXTHS = {"aac": 2, "abd": 3, "acd": 1, "bbb": 6,
          "bbc": 4, "bcc": 2, "cdd": 2, "ddd": 6}


def key(tile):
    return "".join(sorted(tile))


def gain(tile):
    return min(prod(PRICES[t] for t in tile), 84)


def upper(tile):
    return gain(tile)+SLACK.get(key(tile), 0)


def units(tile):
    return SIXTHS.get(key("a" if t in A else t for t in tile), 0)


def contains(tile, word):
    return all(t in pair for t, pair in zip(tile, word))


def certificates():
    for a, b in product(A+B, repeat=2):
        assert sum(upper((a, b, t)) for t in A) == sum(upper((a, b, t)) for t in B)
    assert sum(map(upper, product(A, repeat=3))) == 1307
    for word in WORDS:
        assert sum(map(units, product(*word))) == 6
    assert sum(units(t)*gain(t) for t in TILES) == 6*1307
    assert all(not units(t) or gain(t) == upper(t) for t in TILES)


def enumerate_covers():
    boxes = {t: sum(1 << i for i, w in enumerate(WORDS) if contains(t, w)) for t in TILES}
    assert all(b.bit_count() == 27 for b in boxes.values())
    branches = [[(boxes[t], gain(t)) for t in product(*w)] for w in WORDS]
    scores = Counter()

    def visit(remaining, value):
        if not remaining:
            scores[value] += 1
            return
        i = (remaining & -remaining).bit_length()-1
        for b, v in branches[i]:
            if b & remaining == b:
                visit(remaining ^ b, value+v)

    visit((1 << len(WORDS))-1, 0)
    assert sum(scores.values()) == 154952 and max(scores) == 1293
    print(len(boxes), "tiles,", sum(scores.values()), "covers,", scores[1293], "optimal")


def physical():
    rows = [(A[i], B[j]) for i, r in enumerate(INTERSECTIONS)
            for j, v in enumerate(r) for _ in range(v)]
    assert len(rows) == 36
    assert Counter(t for w in rows for t in w) == {s: 3*v for s, v in PRICES.items()}
    policy = [(x, y, z) for x in B for y in (B if x == "d" else A)
              for z in (B if x == y == "d" else A)]
    counts = Counter()
    for word in product(rows, repeat=3):
        hits = [t for t in policy if contains(t, word)]
        assert len(hits) == 1
        counts[hits[0]] += 1
    assert len(counts) == 27
    assert sum(max(v-2268, 0) for v in counts.values()) == 11745
    print(len(rows)**3, "physical inputs, optimum deficit", 11745)


if __name__ == "__main__":
    certificates()
    enumerate_covers()
    physical()
