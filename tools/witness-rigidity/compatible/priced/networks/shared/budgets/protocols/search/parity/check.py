"""Direct cell check of the weighted parity obstruction and a matching protocol."""

from collections import Counter, defaultdict
from itertools import combinations, permutations
from sys import stdin


def words(n, parity):
    return [x for x in range(1 << n) if x.bit_count() % 2 == parity]


half = [words(5, p) for p in (0, 1)]
odd = words(6, 1)
even = words(6, 0)
bits = [1 << i for i in range(6)]


def read(line):
    score, *masks = map(int, line.split())
    assert len(masks) == 6
    groups = tuple(
        sorted(
            tuple(x for j, x in enumerate(half[i // 3]) if m >> j & 1)
            for i, m in enumerate(masks)
        )
    )
    assert all(groups) and sorted(x for b in groups for x in b) == list(range(32))
    return groups, score


def symmetries():
    for order in permutations(range(5)):
        y = [sum(1 << order[j] for j in range(5) if x >> j & 1) for x in range(32)]
        for t in range(32):
            yield tuple(x ^ t for x in y)


def orbit(g):
    return {
        tuple(sorted(tuple(sorted(p[x] for x in b)) for b in g)) for p in symmetries()
    }


def insert(x, d):
    # Insert the missing bit with odd parity.
    lo = x & (d - 1)
    return lo | ((x - lo) << 1) | ((1 - x.bit_count() % 2) * d)


def cells(g, d):
    # Raw cores only. Row and column indices occupy six bits each.
    m = 0
    for b in g:
        z = [insert(x, d) for x in b]
        col = sum(1 << (x ^ d) for x in z)
        for x in z:
            m |= col << (64 * x)
    return m


def price(g):
    # Regenerate all reserved cells at the last coordinate. Work directly
    # with ordered pairs of six-bit words, independently of diagonal counts.
    raw = {(insert(x, 32), insert(y, 32) ^ 32) for b in g for x in b for y in b}
    reserved = raw.copy()
    for x, y in raw:
        t = x ^ y
        assert t & 32 and x in odd and y in even
        if t.bit_count() == 3:
            for d in bits:
                if d & t:
                    reserved.add((y ^ d, x ^ d))
    n = sum(5 if (x ^ y).bit_count() == 5 else 4 for x, y in reserved)
    assert n % 2 == 0
    return n // 2


def four(m, r, b):
    # Edges of the conflict graph, within one signed direction.
    rows = [x for x in odd if bool(x & r) == b]
    edge = set()
    for x, y in combinations(rows, 2):
        if (m >> (64 * x + (y ^ r)) | m >> (64 * y + (x ^ r))) & 1:
            edge.add((x, y))
    return next(
        (u for u in combinations(rows, 4) if set(combinations(u, 2)) <= edge), None
    )


def triples(local):
    first = []
    states = {}
    for g, v in sorted(local.items()):
        if g in states:
            assert v == states[g]
            continue
        first.append((g, v - 376))
        for z in orbit(g):
            assert z not in states
            states[z] = v
    assert len(first) == 10
    assert Counter(states.values()) == {376: 1200, 380: 240, 388: 5520}
    assert all(price(g) == v for g, v in states.items())
    if len(local) > 12:
        assert local == states
    axes = {d: [(v - 376, cells(g, d)) for g, v in states.items()] for d in bits[:5]}
    tally = Counter()
    for g, a in first:
        if 4 * a > 24:
            continue
        m = cells(g, 32)
        possible = {
            d: [(b, u) for b, u in t if a <= b and 2 * a + 2 * b <= 24 and not m & u]
            for d, t in axes.items()
        }
        for d, e in combinations(axes, 2):
            for b, u in possible[d]:
                for c, v in possible[e]:
                    if u & v or a + b + c + max(b, c) > 24:
                        continue
                    tally[a, min(b, c), max(b, c)] += 1
                    for r in bits[:5]:
                        if r not in (d, e):
                            for s in (False, True):
                                assert four(m | u | v, r, s)
    assert tally == {(0, 0, 0): 10, (0, 0, 12): 4, (0, 4, 4): 2}
    print(
        len(states),
        "states",
        len(first),
        "orbits",
        sum(tally.values()),
        "triples, 96 cliques",
    )


def control():
    # Three actual rectangles for the fractional ceiling. Use the same
    # five-bit set on both sides, with the last bit toggled.
    counts = []
    for g in [(0, 3, 5, 6, 9, 10), (0, 3, 5, 6, 24), (0, 3, 5, 9, 17)]:
        assert set(g) <= set(half[0])
        counts.append(Counter(((x | 32) ^ y).bit_count() for x in g for y in g))
    for h, n in [(1, 6), (3, 20), (5, 6)]:
        assert sum(k * c[h] for k, c in zip((15, 35, 1), counts)) == 45 * n
    assert 32 * (15 + 35 + 1) * 15 == 45 * 544
    assert all(11 * k - k * k <= 30 for k in range(17))
    assert 10 * 192 - 832 == 1088
    print("signed score optimum 544/15")


def upper():
    # The two parties disclose parities on one half of the active coordinates.
    # The other half has the complementary disagreement bit.
    def path(x, y, d):
        if len(d) == 1:
            assert (x ^ y) & d[0]
            return (d[0],)
        left = d[: len(d) // 2]
        a = (x & sum(left)).bit_count() % 2
        b = (y & sum(left)).bit_count() % 2
        return (a, b) + path(x, y, left if a != b else d[len(left) :])

    leaves = defaultdict(set)
    for x in odd:
        for y in even:
            leaves[path(x, y, bits)].add((x, y))
    for leaf, c in leaves.items():
        rows = {x for x, _ in c}
        cols = {y for _, y in c}
        assert len(c) == len(rows) * len(cols)
        assert all((x ^ y) & leaf[-1] for x in rows for y in cols)
    assert len(leaves) == 40
    print(len(leaves), "protocol rectangles")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("checks require Python assertions")
    control()
    triples(dict(read(line) for line in stdin))
    upper()
