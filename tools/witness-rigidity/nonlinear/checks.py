"""Independent checks for width, costs, support sizes and quadratic bias over F3."""
from itertools import product
from small import verifies
from endpoint import eliminate


def degree(values):
    """Boolean Möbius inversion, returning -1 for the zero polynomial."""
    a = list(values)
    step = 1
    while step < len(a):
        for j in range(len(a)):
            if j & step:
                a[j] = (a[j]-a[j-step]) % 3
        step *= 2
    assert step == len(a)
    return max((j.bit_count() for j, v in enumerate(a) if v), default=-1)


def faces(r):
    n = 1 << r
    domain = range(2*n)
    physical = [((w % n) << (r if w >= n else 0)) for w in domain]
    live = [w for w in domain if w % n]
    assert len(live) == len(set(physical)) - 1 == 2*(n-1)
    assert physical[0] == physical[n] == 0
    columns = [[x >> j & 1 for x in physical] for j in range(2*r)]
    assert max(map(degree, columns), default=-1) == (2 if r else -1)
    if r >= 2:
        basis = [[1]+[a[w] for a in columns] for w in live]
        assert len(eliminate(basis, 1+2*r)) == 1+2*r
    if r:
        # Plug in the physical bits from each arm separately.
        assert degree([int(bool(i)) for i in range(n)]) == r
        for bit in (0, 1, 2):
            assert max(degree([bit]+[b]*(n-1)) for b in (0, 1)) == r
    mask = (1 << (r//2))-1
    valid = [int(bool(w & mask)) + int(bool(w & (n-1-mask))) for w in domain]
    assert [w for w in domain if valid[w]] == live
    assert degree(valid) == ((r+1)//2 if r else -1)
    if r <= 4 and r:
        signed = [int(i < n)-int(i % n == 0) for i in range(n*n)]
        assert degree(signed) == r
        assert {i for i, v in enumerate(signed) if v} == {physical[w] for w in live}


def changes(n):
    """All affine first differences, split into positive and negative masks."""
    for a in product(range(3), repeat=n+1):
        p = m = 0
        for z in range(1 << n):
            v = (a[0]+sum(c for i, c in enumerate(a[1:]) if (z >> i) & 1)) % 3
            if v == 1:
                p |= 1 << z
            if v == 2:
                m |= 1 << z
        yield p, m


def extend(n, tables):
    for pos, neg in changes(n):
        for q in tables:
            if not ((q & pos) | (neg & ~q)):
                yield q | ((q ^ pos ^ neg) << (1 << n))


def bias():
    tables = [0, 1]
    for n, target in enumerate([4, 16, 86, 334, 1048, 2972, 8170]):
        tables = list(extend(n, tables))
        assert len(tables) == len(set(tables)) == target
        weights = sorted({t.bit_count() for t in tables})
        size = 2 << n
        assert all(8*w <= 3*size or 2*w == size or 8*w >= 5*size for w in weights)
        assert all(degree([q >> i & 1 for i in range(size)]) <= 2 for q in tables)
        print(n+1, target, weights)


def products():
    for k in (1, 2, 3):
        q = [int(all(((x >> (4*j)) & 15).bit_count() % 3 == 0 for j in range(k)))
             for x in range(1 << (4*k))]
        assert (degree(q), sum(q), sum(q[::2])) == (2*k, 5**k, 2*5**(k-1))
    # Three bits per copy suffice for the standalone five-state object.
    # This proves the matching six-bit upper bound for the grid.
    points = [0, 7, 11, 13, 14]
    for i in range(4):
        assert verifies(range(5), [x >> i & 1 for x in points], 3, 2)
    assert not all(verifies(range(5), [x >> i & 1 for x in points], 3, 1)
                   for i in range(4))
    # Restricting to valid words matters. A decoder can output 2 in a hole.
    assert degree([0, 1, 1, 2]) == 1


if __name__ == '__main__':
    for n in range(10):
        faces(n)
    products()
    bias()
    print('All checks passed')
