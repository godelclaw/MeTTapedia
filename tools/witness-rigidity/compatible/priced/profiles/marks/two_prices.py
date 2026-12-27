"""Cross-check all sharp sizes up to 15 and the effect of a second price on a square."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from marked import components, family, rank
from extremal import lookup, proper, row


def ternary(rows):
    # Store coefficients one and two in disjoint bit sets.
    basis = {}
    for x in rows:
        a, b = x, 0
        while a | b:
            i = (a | b).bit_length()
            if b.bit_length() == i:
                a, b = b, a
            if i not in basis:
                basis[i] = a, b
                break
            c, d = basis[i]
            p, q = ~(a | b), ~(c | d)
            a, b = (a & q) | (p & d) | (b & c), (b & q) | (p & c) | (a & d)
        assert not a & b
    return len(basis)


def square():
    words = proper(4, [(i, (i + 1) % 4) for i in range(4)])
    masks = lookup(words)
    rows = {row(x, masks, (1 << len(words)) - 1) for x in product(range(3), repeat=4)}
    assert len(rows) == 81 and rank(rows) == 15 and ternary(rows) == 18
    types = Counter()
    for chosen in combinations(range(len(words)), 15):
        s = sum(1 << j for j in chosen)
        layers = []
        while s:
            exposed = {x & s for x in rows if (x & s).bit_count() == 1}
            if not exposed:
                break
            layers.append(len(exposed))
            s ^= sum(exposed)
        if not s:
            types[tuple(layers)] += 1
    assert sum(types.values()) == 400
    assert sum(n for t, n in types.items() if len(t) == 2) == 244
    assert types[(10, 5)] == 72
    print("square", sorted(types.items()))


def expected(n, char):
    if char != 2 and n in (2, 4):
        return Q(n, 2)
    return Q(2 ** (n // 3) * (8, 9, 12)[n % 3], 8)


def census():
    best = Counter()
    full = 0
    ties = Counter()
    for n in range(6):
        all_words, _, edges, valid, blocks, marks = family(n)
        for g in range(1 << len(edges)):
            live = all_words
            graph = []
            for i, mask in enumerate(valid):
                if g >> i & 1:
                    live &= mask
                    graph.append(edges[i])
            comp = list(components(n, graph))
            cells = [{v & live for v in b} for b in blocks]
            for a, subs in enumerate(marks):
                k = a.bit_count()
                table = set().union(*(cells[b] for b in subs)) - {0}
                d = len(table)
                if d != 3**n * 2**k:
                    continue
                full += 1
                r = rank(table)
                t = ternary(table)
                assert t == live.bit_count()
                covered = all(a & c for c, _, _ in comp)
                for total in range(2 * n + k, 16) if k else [2 * n]:
                    for char, val in ((2, r), (3, t)):
                        q = Q(d, val)
                        best[total, char] = max(best[total, char], q)
                        assert q <= expected(total, char)
                        tight = q == expected(total, 2)
                        assert tight == (
                            total == 2 * n + k and n - k <= 2 and (char == 2 or covered)
                        )
                        if tight:
                            ties[char] += 1
    for total in (0, *range(2, 16)):
        for char in (2, 3):
            assert best[total, char] == expected(total, char)
        print(total, best[total, 2], best[total, 3])
    print("full", full, "equalities with common formula", dict(ties))
    assert full == 3364


if __name__ == "__main__":
    square()
    census()
