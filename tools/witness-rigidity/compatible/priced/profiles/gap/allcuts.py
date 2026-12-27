"""Crossing types and exact rank certificates for all fields, up to nine vertices.

Integers encode supports of zero-one vectors. Bit j records coordinate j.
No third-party packages are needed.
"""

from collections import Counter
from functools import lru_cache
from math import factorial, prod
from itertools import combinations, combinations_with_replacement, permutations, product

# Numerator and denominator of the candidate maxima over all fields.
MAXIMUM = {
    2: (3, 2),
    3: (2, 1),
    4: (9, 4),
    5: (3, 1),
    6: (4, 1),
    7: (9, 2),
    8: (6, 1),
    9: (8, 1),
}


def bits(mask):
    while mask:
        bit = mask & -mask
        mask -= bit
        yield bit.bit_length() - 1


@lru_cache(None)
def tables(n):
    """Word masks obtainable by restricting to proper colourings."""
    words = list(product(range(3), repeat=n))
    valid = {(1 << len(words)) - 1}
    for i, j in combinations(range(n), 2):
        test = sum(1 << k for k, w in enumerate(words) if w[i] != w[j])
        valid |= {s & test for s in valid}
    return words, sorted(valid - {0})


def crosses(a, b):
    """List each bipartite graph once up to separate relabellings of both parts."""
    size = 1 << a
    perms = [
        tuple(sum(1 << p[i] for i in bits(m)) for m in range(size))
        for p in permutations(range(a))
    ]
    covered = 0
    for cols in combinations_with_replacement(range(size), b):
        if all(tuple(sorted(t[x] for x in cols)) >= cols for t in perms):
            # Count the labelled crossing tables in the orbit independently of any internal edge.
            row_orbit = {tuple(sorted(t[x] for x in cols)) for t in perms}
            labelled = factorial(b) // prod(
                factorial(k) for k in Counter(cols).values()
            )
            covered += labelled * len(row_orbit)
            yield cols
    assert covered == 1 << (a * b)


def signature(a, cols):
    """Apply the two sets of internal restrictions to the crossing table."""
    words_a, valid_a = tables(a)
    words_b, valid_b = tables(len(cols))
    choices = [[(1 << len(words_a)) - 1 for _ in range(3)] for j in cols]
    for k, x in enumerate(words_a):
        for j, m in enumerate(cols):
            for i in bits(m):
                choices[j][x[i]] &= ~(1 << k)
    groups = {}
    for k, y in enumerate(words_b):
        allowed = (1 << len(words_a)) - 1
        for i, c in enumerate(y):
            allowed &= choices[i][c]
        if allowed:
            groups[allowed] = groups.get(allowed, 0) | (1 << k)
    if not groups:
        return
    live_a = live_b = 0
    for support, group in groups.items():
        live_a |= support
        live_b |= group
    left = {m & live_a for m in valid_a} - {0}
    right = {m & live_b for m in valid_b} - {0}
    selectors = {
        tuple(j for j, s in enumerate(groups.values()) if s & m) for m in right
    }
    for mask in left:
        group = [x & mask for x in groups]
        for sel in selectors:
            rows = {group[i] for i in sel}
            rows.discard(0)
            if rows:
                yield tuple(sorted(rows))


def support(rows):
    live = 0
    for row in rows:
        live |= row
    return live


def dual(rows):
    cols = {
        sum(1 << j for j, r in enumerate(rows) if r >> i & 1)
        for i in bits(support(rows))
    }
    return tuple(sorted(cols))


def triangle(rows, need):
    """Extract a triangular submatrix. Each row introduces at least one new column."""
    unused = support(rows)
    for _ in range(need):
        chosen = min(
            (w & unused for w in rows if w & unused), key=int.bit_count, default=0
        )
        if not chosen:
            return False
        unused ^= chosen
    return True


def odd(rows, need):
    """Rank certificate using pivots equal to signed powers of two."""
    matrix = [[int(r >> i & 1) for i in bits(support(rows))] for r in rows]
    for _ in range(need):
        pivot = min(
            (
                (abs(x), i, j)
                for i, row in enumerate(matrix)
                for j, x in enumerate(row)
                if x and abs(x) & (abs(x) - 1) == 0
            ),
            default=None,
        )
        if pivot is None:
            return False
        _, i, j = pivot
        row = matrix.pop(i)
        for k, r in enumerate(matrix):
            if r[j]:
                matrix[k] = [row[j] * u - r[j] * v for u, v in zip(r, row, strict=True)]
    return True


def verify(rows, p, q, need_odd):
    """Use both orientations. Log bound uses the number of distinct nonzero rows."""
    early = max(len(rows), support(rows).bit_count())
    need = (q * early + p - 1) // p
    if not need_odd and (len(rows).bit_length() >= need or triangle(rows, need)):
        return
    columns = dual(rows)
    d = max(len(rows), len(columns))
    k = (q * d + p - 1) // p
    assert (
        d.bit_length() >= k
        or triangle(rows, k)
        or triangle(columns, k)
        or triangle(dual(columns), k)
    )
    if need_odd:
        n = (d + need_odd - 1) // need_odd
        assert (
            d.bit_length() >= n
            or triangle(rows, n)
            or triangle(columns, n)
            or odd(rows, n)
        )


def upper(n):
    p, q = MAXIMUM[n]
    for a in range(1, n // 2 + 1):
        b = n - a
        # A nonzero row has at most six possible allowed sets per active opposite site.
        # With one or two such sites the same bound applies to the transpose.
        if (a == 1 and p >= 3 * q) or (a == 2 and n == 9):
            # In the opposite orientation there are at most 3^a possible input words.
            assert all(
                max(min(6**a, 2**r - 1), min(3**a, 2**r - 1)) * q <= p * r
                for r in range(1, 3**a + 1)
            )
            continue
        total = distinct = 0
        for i, cols in enumerate(crosses(a, b)):
            seen = set()
            for rows in signature(a, cols):
                total += 1
                if rows not in seen:
                    seen.add(rows)
                    verify(rows, p, q, {2: 1, 4: 2}.get(n))
            distinct += len(seen)
        print(
            "parts",
            a,
            b,
            "crossings",
            i + 1,
            "restrictions",
            total,
            "checked",
            distinct,
            flush=True,
        )


def lower(n):
    """D and a rank upper bound from explicit cuts. Each word records the parent of a leaf."""
    parents = {
        2: (0,),
        3: (0, 0),
        4: (0, 1),
        5: (0, 0, 1),
        6: (0, 0, 1, 1),
        7: (0, 0, 1, 2),
        8: (0, 0, 1, 1, 2),
        9: (0, 0, 1, 1, 2, 2),
    }
    links = {5: [(0, 1)], 7: [(0, 1), (1, 2)], 8: [(1, 2)]}
    word = parents[n]
    b = n - len(word)
    right = [
        y
        for y in product(range(3), repeat=b)
        if all(y[u] != y[v] for u, v in links.get(n, []))
    ]
    rows = {
        sum(
            1 << j
            for j, y in enumerate(right)
            if all(x[i] != y[v] for i, v in enumerate(word))
        )
        for x in product(range(3), repeat=len(word))
    } - {0}
    p, q = MAXIMUM[n]
    if n in (2, 4):
        # A matching. In characteristic two each tensor factor J-I has rank two.
        assert len(rows) * q == p * 2**b
        # The matching gives ratio one at n=2 off characteristic two.
        # At n=4 add one isolated vertex to the n=3 example to retain ratio two.
    else:
        assert len(rows) * q == p * len(right)
    print("order", n, "rows", len(rows), "proper columns", len(right), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for n in MAXIMUM:
        lower(n)
        upper(n)
