"""Direct tests for robust directed differences in bounded pair covers."""
from itertools import combinations


def check(n, k, rows):
    points = range(n)
    d = (n - 2)//(k - 1) + 1
    m = len(rows)
    s = k*m - n*d
    assert max(map(int.bit_count, rows)) <= k
    cols = [sum(1 << j for j, row in enumerate(rows) if row & (1 << x))
            for x in points]
    if any(not (a & b) for a, b in combinations(cols, 2)):
        return None
    assert min(map(int.bit_count, cols)) >= d and s >= 0
    assert sum(c.bit_count() - d for c in cols) <= s
    direct = strict = False
    valid = True
    for i, x in enumerate(cols):
        for j, y in enumerate(cols):
            if i == j:
                continue
            l = (x & ~y).bit_count()
            z = m - (x | y).bit_count()
            assert z >= m - 2*d - s
            assert k*l >= 2*n - 4 - (k - 2)*(2*d + s)
            if not l or not z:
                valid = False
            if not l:
                direct = True
                strict |= x != y
        others = [y for j, y in enumerate(cols) if j != i]
        for group in range(1 << (n - 1)):
            private = x
            for b, mask in enumerate(others):
                if group & (1 << b):
                    private &= ~mask
            assert n <= group.bit_count() + 1 + (k - 2)*x.bit_count() + private.bit_count()
    if 2*n > 4 + (k - 2)*(2*d + s) and m > 2*d + s:
        assert valid
    return valid, direct, strict


def census():
    total = strict = fail = 0
    for n in range(2, 5):
        allowed = range(1 << n)
        for mask in range(1 << (1 << n)):
            rows = [r for r in allowed if mask & (1 << r)]
            if not rows or max(map(int.bit_count, rows)) < 2:
                continue
            result = check(n, max(map(int.bit_count, rows)), rows)
            if result is None:
                continue
            total += 1
            fail += not result[0]
            strict += result[2]
    print(total, "pair covers,", fail, "incomplete,", strict, "with proper inclusions")


def robust():
    n = 127
    triples = {tuple(sorted((x, y, x ^ y))) for x, y in combinations(range(1, n+1), 2)}
    assert len(triples) == n*(n - 1)//6
    cols = [set() for _ in range(n + 1)]
    for j, row in enumerate(sorted(triples)):
        for i in row:
            cols[i].add(j)
    # Include two additional, underfilled rows.
    cols[1].add(len(triples))
    cols[2].add(len(triples) + 1)
    cols[3].add(len(triples) + 1)
    d, k, a, m = (n - 1)//2, 3, 2, len(triples) + 2
    assert n > k*k*(k*(a + 1) + 2)
    assert m == (n*d + k - 1)//k + a
    low = min(len(x - y) for x, y in combinations(cols[1:], 2))
    zero = min(m - len(x | y) for x, y in combinations(cols[1:], 2))
    for x, y in combinations(cols[1:], 2):
        assert x & y and x - y and y - x and len(x | y) < m
    print(m, "tests,", n, "columns, minimum forward", low, "minimum zero", zero)


if __name__ == "__main__":
    census()
    robust()
