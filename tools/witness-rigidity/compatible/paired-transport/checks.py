"""Check the model characterization and the uniform center construction."""

from collections import Counter
from itertools import product
from random import Random


def matchings(remaining):
    if not remaining:
        yield ()
        return
    a = min(remaining)
    for b in sorted(remaining - {a}):
        for rest in matchings(remaining - {a, b}):
            yield ((a, b),) + rest


def colors(n, edges):
    return [next(i for i, pair in enumerate(edges) if x in pair) for x in range(n)]


def model(n, ms):
    edges = [e for m in ms for e in m]
    for root in range(n):
        paint = {root: 0}
        while True:
            for a, b in edges:
                if a in paint:
                    paint[b] = 1 - paint[a]
                if b in paint:
                    paint[a] = 1 - paint[b]
            if all((a in paint) == (b in paint) for a, b in edges):
                break
        local = [e for e in edges if e[0] in paint]
        if len(set(local)) == len(local) and all(paint[a] != paint[b] for a, b in local):
            return True
    return False


def full(labels, a, b):
    # Check the two conditions directly on finite record populations.
    return (all(sorted(s[x] for x in a) == sorted(s[x] for x in b) for s in labels)
            and all(sum(s[x] == s[y] for s in labels) <= 1 for x in a for y in b))


def classify(n):
    hits = Counter()
    laws = [(tuple(i for i in range(n) if w[i] == 1),
             tuple(i for i in range(n) if w[i] == 2))
            for w in product(range(3), repeat=n) if w.count(1) == w.count(2) > 0]
    for ms in product(list(matchings(set(range(n)))), repeat=3):
        labels = [colors(n, m) for m in ms]
        actual = any(full(labels, a, b) for a, b in laws)
        assert actual == model(n, ms)
        hits[actual] += 1
    print("ordered triples", sum(hits.values()), "full", hits[True])


def draw(perm, r, avoid):
    selected = set()
    for _ in range(r):
        exits = {perm[x] for x in selected} - selected
        if not exits:
            for x in range(len(perm)):
                if x in selected:
                    continue
                z = x
                for _ in range(r):
                    if z in avoid:
                        break
                    z = perm[z]
                else:
                    exits.add(x)
                    break
        assert len(exits) == 1 and exits.isdisjoint(avoid)
        selected.update(exits)
    return selected


def test_centers(k, r, rng):
    m = k * r + 1
    leaves = m - r
    n = max(m, k * r * leaves + r, 2 * leaves)
    # Independent random cyclic shifts, conjugated by a new permutation.
    shifts = rng.sample(range(n), k)
    order = rng.sample(range(n), n)
    ps = [[order[(x + shift) % n] for x in range(n)] for shift in shifts]
    inv = [[0] * n for _ in ps]
    for i, row in enumerate(ps):
        for x, y in enumerate(row):
            inv[i][y] = x
    run = [inv[1][ps[0][x]] for x in range(n)]

    def batch(used):
        avoid = {row[y] for row in inv for y in used}
        centers = draw(run, r, avoid)
        nbr = {row[x] for row in ps for x in centers}
        assert len(nbr) <= leaves and nbr.isdisjoint(used)
        nbr.update(sorted(set(range(n)) - nbr - used)[:leaves - len(nbr)])
        return centers, nbr

    a, u = batch(set())
    b, v = batch(u)
    left = sorted(a) + sorted(x + n for x in v)
    right = sorted(b) + sorted(x + n for x in u)
    assert len(left) == len(right) == m and set(left).isdisjoint(right)

    def label(i, x):
        return x if x < n else inv[i][x - n]

    def count(i):
        return sum((Counter(label(i, x) for x in left) &
                    Counter(label(i, x) for x in right)).values())

    def reward(x, y):
        return sum(label(i, x) == label(i, y) for i in range(k))

    # Dynamic programming over subsets for the common assignment.
    dp = {0: 0}
    for x in left:
        new = {}
        for j, y in enumerate(right):
            score = reward(x, y)
            for mask, w in dp.items():
                if not mask >> j & 1:
                    key = mask | 1 << j
                    new[key] = max(new.get(key, 0), w + score)
        dp = new
    common = dp[(1 << m) - 1]
    assert common == 2 * r
    assert sum(count(i) for i in range(k)) - common == 2 * r * (k - 1)


if __name__ == "__main__":
    classify(6)
    rng = Random(71)
    cases = [(k, r) for k in range(2, 7) for r in range(1, 13 // k + 1)] * 4
    for k, r in cases:
        test_centers(k, r, rng)
    print("uniform assignments", len(cases))
