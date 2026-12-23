"""Small independent checks for disclosure, adaptive reads and delayed prices."""

from functools import cache
from itertools import combinations, product
from math import comb


def subsets(n):
    return range(1 << n)


def partitions(n):
    """Enumerate all partitions of inputs into nonempty message classes."""
    if not n:
        yield ()
        return
    for blocks in partitions(n - 1):
        yield blocks + ((n - 1,),)
        for i, block in enumerate(blocks):
            yield blocks[:i] + (block + (n - 1,),) + blocks[i + 1:]


def can_answer(rows, block, t):
    # The decoder can ignore infeasible input/menu pairs.
    possible = t
    for i in block:
        if rows[i] & t:
            possible &= rows[i]
    return not t or bool(possible)


def protocols(n, k):
    blocks = list(partitions(n))
    tested = 0
    for rows in product(subsets(k), repeat=n):
        # Early cost by testing every possible set of decoder outputs.
        early = max(min(d.bit_count() for d in subsets(k)
                        if d & t == d and all(not row & t or row & d for row in rows))
                    for t in subsets(k))
        induced = max(t.bit_count() for t in subsets(k)
                      if all(any(row & t == bit for row in rows)
                             for bit in (1 << j for j in range(k)) if bit & t))
        assert early == induced

        # Late cost by explicitly checking common answers on every menu.
        late = min(len(bs) for bs in blocks
                   if all(can_answer(rows, b, t) for b in bs for t in subsets(k)))
        width = max(len(s) for l in range(n + 1) for s in combinations(rows, l)
                    if all(a & ~b and b & ~a for a, b in combinations(s, 2)))
        assert late == width
        verify = min(len(bs) for bs in blocks if all(
            len({rows[i] >> j & 1 for i in b}) == 1 for b in bs for j in range(k)))
        assert verify == len(set(rows))
        assert early <= late <= verify
        tested += 1
    return tested


def cube(m):
    """Produce actual labels by the symmetric chain decomposition of the cube."""
    chains = [[0]]
    for i in range(m):
        longer = []
        for chain in chains:
            with_bit = [x | 1 << i for x in chain]
            longer.append(chain + with_bit[-1:])
            if len(chain) > 1:
                longer.append(with_bit[:-1])
        chains = longer
    labels = {x: j for j, chain in enumerate(chains) for x in chain}
    assert len(labels) == sum(map(len, chains)) == 1 << m
    assert len(chains) == comb(m, m // 2)
    for chain in chains:
        # A chain's viable inputs under a fixed menu form an initial segment.
        # An alternative covering the last viable input covers the entire segment.
        assert all(x & y == x for x, y in zip(chain, chain[1:]))
    middle = [x for x in labels if x.bit_count() == m // 2]
    for x, y in combinations(middle, 2):
        # The menu containing x and y forces different answers on these inputs.
        assert x & ~y and y & ~x and labels[x] != labels[y]
    return len(labels), len(chains)


def reads(m):
    """Minimax over all adaptive bit queries, with free local computation."""
    coords = tuple(1 << j for j in range(m))
    worst = 0
    for a, b in combinations(subsets(m), 2):
        @cache
        def depth(inputs):
            if all(x & ~a == 0 for x in inputs) or all(x & ~b == 0 for x in inputs):
                return 0
            choices = []
            for bit in coords:
                lo = tuple(x for x in inputs if not x & bit)
                hi = tuple(x for x in inputs if x & bit)
                if lo and hi:
                    choices.append(1 + max(depth(lo), depth(hi)))
            return min(choices)

        d = depth(tuple(x for x in subsets(m) if not x & ~a or not x & ~b))
        assert d == min((a & ~b).bit_count(), (b & ~a).bit_count())
        worst = max(worst, d)
        depth.cache_clear()
    assert worst == m // 2
    return comb(1 << m, 2)


def budgets(n):
    pairs = list(combinations(range(n), 2))
    for mask in subsets(len(pairs)):
        edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
        conflict = set()
        last = [set() for _ in range(n)]
        for t in range(len(edges)):
            rows = [{(j, b) for j, pair in enumerate(edges) for b in range(2)
                     if j + int(pair[b] != x) <= t} for x in range(n)]
            assert all(before <= after for before, after in zip(last, rows))
            conflict.update((x, y) for x, y in pairs
                            if rows[x] - rows[y] and rows[y] - rows[x])
            last = rows
        assert conflict == set(edges)
    return 1 << len(pairs)


def ternary():
    # Exhaust every scalar quadratic on one pair in canonical coordinates.
    letters = list(product(range(3), repeat=2))
    bad = {(1, 2), (2, 1)}
    count = 0
    for coeff in product(range(3), repeat=6):
        def p(a, b):
            return sum(c * u for c, u in zip(coeff, (1, a, b, a*a, a*b, b*b))) % 3
        good_image = {p(*x) for x in letters if x not in bad}
        if good_image.isdisjoint(p(*x) for x in bad):
            assert len(good_image) == 2
            assert len({(p(1, b) - p(0, b)) % 3 for b in range(3)}) == 3
            count += 1
    assert count == 18

    # A triangular mixed dependence with a nonvanishing pure quadratic
    # part in every nonzero direction, including on the vertical cube.
    m = 3
    yes, no = set(), set()
    for word in product(letters, repeat=m):
        row = tuple(((a+b) % 3, (a*a+b*b) % 3, a*word[i-1][1] % 3 if i else 0)
                    for i, (a, b) in enumerate(word))
        (no if bad.intersection(word) else yes).add(row)
        assert any(square for _, square, _ in row) == any(a or b for a, b in word)
    assert yes.isdisjoint(no) and len(yes) >= 3**m
    return count, len(yes)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("The checks use Python assertions")
    print("incidence tables", protocols(3, 4) + protocols(4, 3))
    print("cube inputs and labels", *cube(12))
    print("adaptive pairs", sum(reads(m) for m in range(7)))
    print("graphs", budgets(5))
    print("one-site separators and triangular legal image size", *ternary())
