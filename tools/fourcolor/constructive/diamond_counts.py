"""Finite identities for two hexagons flanked by pentagons.

Compare LocalPortDiamondTen, LocalPortDiamondSigns and LocalPortDiamondScores.
A word represents a labelled field only for a pointwise check. No orbit size
enters these checks. The cancellation over actual fields is proved in Lean.
"""

from itertools import product


WORDS = {
    3: "01010123",
    7: "01010213",
    12: "01012023",
    17: "01012123",
    28: "01020203",
    32: "01021023",
    35: "01021213",
    36: "01021231",
    38: "01021301",
    41: "01021321",
    44: "01023023",
    46: "01023123",
}
PLAYS = (
    (36, 3, 2, None),
    (41, 1, 2, 36),
    (38, 2, 5, 41),
    (28, 2, 0, 38),
    (17, 2, 1, 3),
    (35, 3, 0, 17),
    (12, 2, 0, 35),
    (32, 3, 2, 12),
    (44, 2, 4, 32),
    (46, 3, 6, 7),
)

# Mask relative to the first colour, four probe sites, initial gap, coefficient.
FIRST = """
10010101 0156 0 -2
10010101 0456 4 2
10011010 0135 0 1
10011010 0137 0 -1
10011010 0167 0 1
10011010 0567 5 1
10011010 1356 2 -1
10011010 3567 4 -1
10101011 0123 0 1
10101011 0125 0 -1
10101011 0145 0 1
10101011 0345 3 -1
10101011 1234 1 1
10101011 2345 2 -1
"""

SECOND = """
10000101 0156 0 2
10011010 0167 0 -1
10011010 0567 5 1
10100101 0123 0 -1
10100101 0126 0 1
"""

MIDDLE = """
100010 0345 0 -2
100101 0234 0 4
101000 0123 0 14
101010 0123 0 -1
101010 0125 0 3
101010 0145 0 4
101010 0345 3 2
101010 2345 2 -2
101011 0123 0 -2
110010 1345 1 4
110100 0234 1 -2
110101 2345 1 -4
"""

FAR = """
100010 0345 0 2
100100 0235 0 2
100101 0234 0 2
101010 0123 0 -2
101010 0125 0 1
101010 0145 0 3
101010 0345 3 2
110100 0234 1 -2
"""


def names(w):
    palette = {}
    return tuple(palette.setdefault(c, len(palette)) for c in w)


def orientations(w):
    for offset in (0, 4):
        for step in (1, -1):
            yield tuple(w[(offset + step*i) % 8] for i in range(8))


def shape(w):
    return min(map(names, orientations(w)))


CODES = {k: shape(tuple(map(int, v))) for k, v in WORDS.items()}


def rings(n):
    for tail in product(range(4), repeat=n-2):
        w = (0, 1) + tail
        if names(w) == w and all(x != w[i-1] for i, x in enumerate(w)):
            yield w


def partial(w):
    u, c, d, s, r, q, a, b = w
    for t in range(4):
        if t not in (b, u, c):
            for x in range(4):
                if x not in (q, a, b, t):
                    for y in range(4):
                        if y not in (c, d, s, t):
                            yield (x, t, y, s, r, q)


def fill(w):
    return any(len(set(v)) < 4 for v in partial(w))


def trap(v):
    x, t, y, s, r, q = v
    return (t == r and s == q) or (t == s and y == r)


def arc(i, j, k):
    return min(i, j) < k <= max(i, j)


def play(k, d, i, prev):
    w = tuple(map(int, WORDS[k]))
    turns = {j for j in range(8) if w[j] ^ w[(j+1) % 8] != d}
    assert i in turns and len(turns) >= 2
    for j in turns - {i}:
        for side in (None, True, False):
            out = tuple(c ^ d if arc(i, j, a) and (side is None or (c in (0, d)) == side)
                        else c for a, c in enumerate(w))
            if fill(out) or (prev is not None and shape(out) == CODES[prev]):
                break
        else:
            raise AssertionError((k, j))
    return len(turns)-1


def probes(table):
    for row in table.strip().splitlines():
        mask, sites, start, coeff = row.split()
        x, y, u, v = map(int, sites)
        i = int(start)
        assert mask[x] == mask[u] != mask[v] == mask[y]
        turns = {j for j in range(len(mask)) if mask[j] != mask[(j+1) % len(mask)]}
        assert i in turns
        for j in turns - {i}:
            assert arc(i, j, x) != arc(i, j, u) or arc(i, j, y) != arc(i, j, v)
        yield tuple(map(int, mask)), x, y, u, v, int(coeff)


def weight(w, rules):
    total = 0
    for d in (1, 2, 3):
        m = tuple((v ^ w[0]) in (0, d) for v in w)
        for mask, x, y, u, v, a in rules:
            if m == mask:
                total += a if (w[x] == w[u]) == (w[y] == w[v]) else -a
    return total


def replay():
    raw = set(rings(8))
    outside = {w for w in raw if not fill(w)}
    left = {shape(w) for w in outside}
    print(len(raw), "cyclic words,", len(outside), "unfilled,", len(left), "unfilled shapes")
    assert len(set(CODES.values())) == len(CODES) and set(CODES.values()) <= left
    replies = 0
    for batch, target, table in ((PLAYS[:4], 3, FIRST), (PLAYS[4:8], 7, SECOND),
                                 (PLAYS[8:], None, None)):
        for k, d, i, prev in batch:
            assert prev is None or CODES[prev] not in left
            replies += play(k, d, i, prev)
            left.remove(CODES[k])
        if target is not None:
            rules = list(probes(table))
            score = {w: sum(weight(v, rules) for v in orientations(w)) for w in left}
            assert min(score.values()) >= 0 and score[CODES[target]] > 0
            left.remove(CODES[target])
    danger = {shape(w) for w in outside if any(map(trap, partial(w)))}
    assert danger.isdisjoint(left)
    print(replies, "gap replies,", len(danger), "threat shapes excluded")
    middle, far = list(probes(MIDDLE)), list(probes(FAR))
    full = [v for v in rings(6) if len(set(v)) == 4]
    for v in full:
        if not trap(v):
            a, b, c, _, e, _ = [int(v.count(x) == 1) for x in v]
            assert weight(v, middle) == 2*(b - 2*(a+c))
            assert weight(v, far) == 2*(e - (a+c))
    print(len(full), "full hexagon words,", sum(not trap(v) for v in full), "after exclusions")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the identity checks")
    replay()
