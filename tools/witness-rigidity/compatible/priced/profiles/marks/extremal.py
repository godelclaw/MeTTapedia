"""Direct checks of the cycle construction and the sharp ratio with full rows."""

from itertools import product, combinations
from marked import family, rank


def proper(n, edges):
    return [
        w for w in product(range(3), repeat=n) if all(w[i] != w[j] for i, j in edges)
    ]


def lookup(words):
    return [
        [sum(1 << j for j, y in enumerate(words) if y[v] == c) for c in range(3)]
        for v in range(len(words[0]))
    ]


def row(x, masks, all_bits):
    r = all_bits
    for m, c in zip(masks, x, strict=True):
        r &= ~m[c]
    return r


def test(y):
    f = y[0] == 1
    x = [0 if f else 1] * len(y)
    old = 1 if f else 0
    for i in range(1, len(y)) if f else range(len(y) - 1, 0, -1):
        assert old != y[i]
        x[i] = 3 - old - y[i]
        old = y[i]
    return tuple(x)


def cycle(n):
    words = proper(n, [(i, (i + 1) % n) for i in range(n)])
    selected = [w for w in words if w[0] != 2 or (w[1] == 0 and w[-1] == 1)]
    assert len(selected) == 3 * 2 ** (n - 2) + (-1) ** n
    if n % 2 == 0:
        assert len(selected) ** 4 >= 13**n
    masks = lookup(selected)
    full = (1 << len(selected)) - 1
    for i, w in enumerate(selected):
        assert row(test(w), masks, full) == 1 << i
    print("cycle", n, len(words), len(selected))
    if n == 4:
        # A larger identity minor would contain a 14-column subminor.
        masks = lookup(words)
        all_bits = (1 << len(words)) - 1
        rows = {row(x, masks, all_bits) for x in product(range(3), repeat=4)}
        for cols in combinations(range(len(words)), 14):
            s = sum(1 << j for j in cols)
            hits = {r & s for r in rows}
            assert any(1 << j not in hits for j in cols)
        assert rank(rows) == 15


def count(n):
    all_words, _, edges, valid, blocks, marks = family(n)
    saturated = equal = loss = 0
    for g in range(1 << len(edges)):
        live = all_words
        for i, mask in enumerate(valid):
            if g >> i & 1:
                live &= mask
        cells = [{v & live for v in b} for b in blocks]
        for a, subs in enumerate(marks):
            k = a.bit_count()
            table = set().union(*(cells[b] for b in subs)) - {0}
            d = len(table)
            if d != 3**n * 2**k:
                if n <= 3 and d and rank(table) ** 4 < 81**k * 13 ** (n - k):
                    loss += 1
                continue
            saturated += 1
            r = rank(table)
            assert 81**k * 13 ** (n - k) <= r**4
            for extra in range(1 + bool(k)):
                total = 2 * n + k + extra
                assert d**3 <= 2**total * r**3
                tie = d**3 == 2**total * r**3
                assert tie == (k == n and g == extra == 0)
                equal += tie
    return saturated, equal, loss


def chords():
    n = 10
    edges = [(i, (i + 1) % n) for i in range(n)] + [(0, 4), (2, 7), (5, 9)]
    words = proper(n, edges)
    masks = lookup(words)
    full = (1 << len(words)) - 1
    rows = {row(x, masks, full) for x in product(range(3), repeat=n)} - {0}
    assert (len(rows), rank(rows), len(words)) == (31704, 300, 300)
    assert len(rows) < 3**n and len(rows) ** 3 > 2 ** (2 * n) * len(words) ** 3


if __name__ == "__main__":
    for n in range(3, 13):
        cycle(n)
    s, e, bad = (sum(c) for c in zip(*(count(n) for n in range(6)), strict=True))
    print("full", s, "ties", e, "small failures without full rows", bad)
    assert (s, e) == (3364, 6) and bad > 0
    chords()
