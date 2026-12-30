"""Independently multiply the partial designs, then recover the hidden word."""
from itertools import product, combinations
from collections import Counter

from separation import panel


def table(n):
    if n == 35:
        return [(x, (x+y) % n, (x+2*y) % n, (x+3*y) % n)
                for x, y in product(range(n), repeat=2)]
    s = n//4
    old = table(s)
    r = (0, 2, 3, 1)
    four = [(x, y, x ^ y, x ^ r[y]) for x, y in product(range(4), repeat=2)]
    return [tuple(i*s+j for i, j in zip(a, b)) for a in four for b in old]


def assemble(word):
    if len(word) == 1:
        return panel(word[0])
    h = len(word)//4
    s = 35*h
    rows = {frozenset(i*s+j for j in row) for i in range(4)
            for row in assemble(word[i*h:(i+1)*h])}
    rows.update(frozenset(i*s+j for i, j in enumerate(row)) for row in table(s))
    return rows


def recover(rows, n):
    d = (n+1)//3
    assert len(rows)*4 == d*n
    pairs = Counter()
    cols = [set() for _ in range(n)]
    for j, r in enumerate(rows):
        assert len(r) == 4
        pairs.update(combinations(sorted(r), 2))
        for i in r:
            cols[i].add(j)
    for i, j in combinations(range(n), 2):
        doubled = i//35 == j//35 and j-i in (1, 34)
        assert pairs[i, j] == 1 + doubled
        assert pairs[i, j] < d and len(rows) > 2*d
    out = []
    for i, col in enumerate(cols):
        assert len(col) == d
        masks = [col & c for j, c in enumerate(cols) if j != i]
        if n <= 140:
            hits = max(len(x | y) for x, y in combinations(masks, 2))
        else:
            big = [x for x in masks if len(x) == 2]
            assert len(big) == 2 and max(map(len, masks)) == 2
            hits = max(3, len(big[0] | big[1]))
        assert 3 <= hits <= 4
        out.append(hits-3)
    return tuple(out)


if __name__ == "__main__":
    for n in (35, 140):
        t = table(n)
        assert len(t) == n*n
        for i, j in combinations(range(4), 2):
            assert {(r[i], r[j]) for r in t} == set(product(range(n), repeat=2))
    for k in (1, 4, 16):
        words = list(product((0, 1), repeat=k)) if k < 16 else [
            tuple(i >> j & 1 for i in range(k)) for j in range(4)]
        distinct = set()
        for w in words:
            rows = assemble(w)
            y = recover(rows, 35*k)
            assert y == tuple(x for x in w for _ in range(35))
            distinct.add(y)
        assert len(distinct) == len(words)
        print(35*k, "columns,", len(rows), "rows,", len(words), "distinct decoded words")
