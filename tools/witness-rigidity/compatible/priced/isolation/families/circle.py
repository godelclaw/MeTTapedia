"""Direct checks of short columns, cuts of a circular interval, and 35-column arrays."""

from itertools import combinations
from math import comb, lcm


def crosses(a, b):
    return bool((a & b) and (a & ~b) and (b & ~a))


def enumerate_families(m):
    sets = [x for x in range(1, 1 << m) if 2 * x.bit_count() <= m]
    bound = comb(m-1, m//2-1)
    unit = lcm(*(comb(m-1, k-1) for k in range(1, m//2+1)))
    costs = {x: unit // comb(m-1, x.bit_count()-1) for x in sets}
    count = tight = largest = 0

    def visit(candidates, weight, size):
        nonlocal count, tight, largest
        count += 1
        tight += weight == unit
        assert weight <= unit
        largest = max(size, largest)
        while candidates:
            x = candidates.pop()
            visit([y for y in candidates if crosses(x, y)], weight + costs[x], size + 1)

    visit(sets, 0, 0)
    assert largest == bound
    print(m, count, "short antichains", tight, "weighted equalities", largest, "maximum")


def arcs(m):
    masks = {(a, s): sum(1 << ((a + x) % m) for x in range(s))
             for a in range(m) for s in range(1, m//2 + 1)}
    checks = 0
    assert len(set(masks.values())) == len(masks)
    for length in range(1, m//2 + 1):
        pivot = masks[0, length]
        buckets = [[] for _ in range(length)]
        for (start, size), mask in masks.items():
            if mask == pivot or crosses(pivot, mask):
                key = start if start < length else (start + size) % m
                assert 0 <= key < length
                buckets[key].append(mask)
        for group in buckets:
            for first, second in combinations(group, 2):
                checks += 1
                assert not crosses(first, second)
    return checks


def example():
    columns = [1 | sum(1 << y for y in block) for block in combinations(range(1, 8), 3)]
    rows = [sum(1 << i for i, mask in enumerate(columns) if mask >> y & 1)
            for y in range(8)]
    n = len(columns)
    assert n == 35 and len(set(rows)) == 8
    for i, j in combinations(range(n), 2):
        assert len({(s >> i & 1, s >> j & 1) for s in rows}) == 4
    # Bit i encodes a core site. Bits n+2*i and n+2*i+1 encode its pads.
    def term(s):
        return sum(3 << (n+2*i) if s >> i & 1 else 1 << i for i in range(n))

    old = [term((1 << i) | (1 << j)) for i, j in combinations(range(n), 2)]
    new = list(map(term, rows))
    assert {e.bit_count() for e in old} == {37} and max(map(int.bit_count, new)) == 70
    for k in range(3):
        for sites in combinations(range(3*n), k):
            zeros = sum(1 << i for i in sites)
            assert any(not zeros & e for e in old) == any(not zeros & e for e in new)
    print(n, "columns", len(old), "old terms", len(new), "new terms")


def main():
    for m in range(2, 7):
        enumerate_families(m)
    print(sum(arcs(m) for m in range(2, 41)), "pairs with the same cut")
    example()


if __name__ == "__main__":
    main()
