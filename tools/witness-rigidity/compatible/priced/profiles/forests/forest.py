"""Direct compatibility tables for the private-leaf theorem. Standard library only."""

from collections import Counter
from itertools import combinations, product
from functools import lru_cache


COLORS = range(3)


@lru_cache(None)
def tables(n):
    words = list(product(COLORS, repeat=n))
    binary = list(product(range(2), repeat=n))
    rows = {
        x: sum(
            1 << j
            for j, y in enumerate(words)
            if all(u != v for u, v in zip(x, y, strict=True))
        )
        for x in words
    }
    check = {
        y: sum(
            1 << j
            for j, x in enumerate(binary)
            if all(v == 2 or u == v for u, v in zip(x, y, strict=True))
        )
        for y in words
    }
    return words, rows, check


def rank(rows):
    basis = {}
    for row in rows:
        while row:
            i = row.bit_length()
            if i not in basis:
                basis[i] = row
                break
            row ^= basis[i]
    return len(basis)


def roots(n, edges):
    """Grow a spanning forest without using the leaf deletion criterion."""
    parent = {}
    for start in range(n):
        if start in parent:
            continue
        parent[start] = None
        stack = [start]
        while stack:
            v = stack.pop()
            for e in edges:
                if v not in e:
                    continue
                u = sum(e) - v
                if u not in parent:
                    parent[u] = v
                    stack.append(u)
    return parent


def isolate(words, rows, live, parent):
    seeds = [i for i in parent if parent[i] is None]
    chosen = sum(
        1 << i
        for i, y in enumerate(words)
        if live >> i & 1 and all(y[j] != 2 for j in seeds)
    )
    for j, y in enumerate(words):
        if not (chosen >> j & 1):
            continue
        row = tuple(
            3 - y[v] - (2 if parent[v] is None else y[parent[v]]) for v in range(len(y))
        )
        assert (rows[row] & chosen) == 1 << j
    assert 3 ** len(seeds) * chosen.bit_count() == 2 ** len(seeds) * live.bit_count()
    return chosen.bit_count()


def stats(n, edges):
    words, rows, check = tables(n)
    live = sum(
        1 << i for i, y in enumerate(words) if all(y[u] != y[v] for u, v in edges)
    )
    parent = roots(n, edges)
    tree_edges = sum(p is not None for p in parent.values())
    assert tree_edges <= len(edges)
    r = rank(a & live for a in rows.values())
    assert r == rank(check[y] for i, y in enumerate(words) if live >> i & 1)
    assert (r == 2**n) == (tree_edges == len(edges))
    lower = isolate(words, rows, live, parent)
    assert lower <= r <= live.bit_count()
    if tree_edges == len(edges):
        assert lower == r
    return live, r, lower


def small_graphs():
    count = Counter()
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [p for j, p in enumerate(pairs) if mask >> j & 1]
            live, r, lower = stats(n, edges)
            count["graphs"] += 1
            count["forests"] += r == 2**n
            count["no proper word"] += not live
            count["root bound sharp for binary rank"] += lower == r
    assert count["graphs"] == 1100 and count["forests"] == 340
    print(dict(count))


def levels(rows, columns):
    """Exact sizes of induced and triangular minors by deleting private columns."""
    profiles = set()
    for row in rows:
        bits = sum(1 << j for j, k in enumerate(columns) if row >> k & 1)
        if bits:
            profiles.add(bits)
    assert len(columns) <= 18
    easy = ordered = 0
    feasible = bytearray(1 << len(columns))
    feasible[0] = 1
    for s in range(1, len(feasible)):
        unique = 0
        for r in profiles:
            hit = s & r
            if hit and hit & (hit - 1) == 0:
                unique |= hit
        if unique == s:
            easy = max(easy, s.bit_count())
        if unique and feasible[s ^ unique]:
            feasible[s] = 1
            ordered = max(ordered, s.bit_count())
    return easy, ordered


def arbitrary_menus():
    words, rows, check = tables(2)
    counts = Counter()
    for s in range(1 << len(words)):
        columns = [j for j in range(len(words)) if s >> j & 1]
        r = rank(a & s for a in rows.values())
        assert r == rank(check[words[i]] for i in columns)
        easy, ordered = levels(rows.values(), columns)
        assert easy <= ordered <= r <= 4
        assert 4 * len(columns) <= 9 * easy
        counts[easy, ordered, r] += 1
    print(
        "menus",
        sum(counts.values()),
        "strict gaps",
        sum(k for (a, b, c), k in counts.items() if a < c),
    )


def cycles():
    for n in range(3, 9):
        # Build columns directly for larger examples.
        if n > 5:
            words = list(product(COLORS, repeat=n))
            cols = [y for y in words if all(y[i] != y[i - 1] for i in range(n))]
            by_site = [
                [sum(1 << j for j, y in enumerate(cols) if y[i] != c) for c in COLORS]
                for i in range(n)
            ]

            def bits(x):
                mask = (1 << len(cols)) - 1
                for i, c in enumerate(x):
                    mask &= by_site[i][c]
                return mask

            rows = [bits(x) for x in words]
            r = rank(rows)
        else:
            live, r, _ = stats(n, [(i, (i + 1) % n) for i in range(n)])
            words, table, _ = tables(n)
            rows = [v & live for v in table.values()]
            cols = [i for i in range(len(words)) if live >> i & 1]
        profile_count = len(set(rows) - {0})
        if n % 2 == 0:
            assert profile_count == 3**n
        else:
            assert 0 in rows
        assert r < 2**n
        result = levels(rows, cols) if n <= 4 else None
        if n == 3:
            assert (r, result) == (5, (5, 5))
        if n == 4:
            assert (r, result) == (15, (13, 15))
        print(
            "cycle",
            n,
            "nonempty profiles",
            profile_count,
            "columns",
            len(cols),
            "binary rank",
            r,
            "minor sizes",
            result,
        )


if __name__ == "__main__":
    small_graphs()
    arbitrary_menus()
    cycles()
