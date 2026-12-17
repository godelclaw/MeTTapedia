"""Exhaust the one-relation binary switches on up to six marks.

Rows use one positive and one negative bitset for arithmetic in F3.
These are computational counts. The six-mark construction has a separate
Lean proof that does not use this enumeration.
"""
from collections import Counter
from itertools import combinations, product


def plus(u, v):
    a, b = u
    c, d = v
    x = a | b
    y = c | d
    return (a & ~y) | (c & ~x) | (b & d), (b & ~y) | (d & ~x) | (a & c)


def encode(row):
    a = b = 0
    for i, t in enumerate(row):
        if t % 3 == 1:
            a |= 1 << i
        elif t % 3 == 2:
            b |= 1 << i
    return a, b


def reduce_row(pivots, x):
    while x[0] | x[1]:
        nz = x[0] | x[1]
        bit = nz & -nz
        if bit not in pivots:
            return x
        y = pivots[bit]
        x = plus(x, y[::-1] if x[0] & bit else y)
    return 0, 0


def insert(pivots, x):
    a, b = reduce_row(pivots, x)
    nz = a | b
    if nz:
        bit = nz & -nz
        pivots[bit] = (a, b) if a & bit else (b, a)


def feature(w, h):
    # Terms h and h^2 cancel on h in {0,1} as both blank words must work.
    return w + [a*b for i, a in enumerate(w) for b in w[i:]] + [h*a for a in w]


def succeeds(fixed, doubles, key_tests, split, mask):
    pivots = fixed.copy()
    for i, pair in enumerate(doubles):
        insert(pivots, pair[(mask >> i) & 1])
    # A pure mark relation forces an illegal mark at the blank key.
    if any(b >= split for b in pivots):
        return False
    for x in key_tests:
        a, b = reduce_row(pivots, x)
        # When all key columns reduce to zero, the forced mark is
        # minus the residual. A positive entry forces a minus one.
        if (a | b) & (split-1) == 0 and a:
            return False
    return True


def orbits(n, p):
    pairs = list(combinations(range(n), 2))
    moves = []
    for i in range(n-1):
        if i+1 == p:
            continue
        def perm(j):
            return i+i+1-j if i <= j <= i+1 else j

        moves.append([pairs.index(tuple(sorted((perm(a), perm(b)))))
                      for a, b in pairs])
    if n == 2*p:
        moves.append([pairs.index(tuple(sorted(((a+p) % n, (b+p) % n))))
                      for a, b in pairs])
    done = set()
    for mask in range(1 << len(pairs)):
        if mask in done:
            continue
        queue = [mask]
        done.add(mask)
        for x in queue:
            for m in moves:
                y = sum(1 << j for i, j in enumerate(m) if x & (1 << i))
                if y not in done:
                    queue.append(y)
                    done.add(y)
        yield mask, len(queue)


def search(n):
    k = n-1
    split = 1 << len(feature([0]*k, 0))
    key_tests = [encode(feature(list(w), h))
                 for h in range(2) for w in product(range(3), repeat=k)]
    count = Counter()
    for p in range(n//2+1):
        axis = [1]*p + [-1]*(n-p)

        def row(v, h):
            w = [(a+v[-1]*t) % 3 for a, t in zip(v[:-1], axis[:-1], strict=True)]
            return encode(feature(w, h)+v)

        singles = [[int(i == j) for j in range(n)] for i in range(n)]
        fixed = {}
        for v in singles:
            insert(fixed, row(v, 0))
        doubles = [[row([a+b for a, b in zip(u, v, strict=True)], h)
                    for h in range(2)] for u, v in combinations(singles, 2)]
        total = 0
        for mask, size in orbits(n, p):
            yes = succeeds(fixed, doubles, key_tests, split, mask)
            count[yes] += 1
            total += size
            if yes:
                print("success", n, p, mask, "orbit size", size)
        assert total == 1 << (n*(n-1)//2)
    print(n, count[False]+count[True], "orbits,", count[True], "successful")
    return count[True]


if __name__ == "__main__":
    for length in range(1, 7):
        assert (search(length) > 0) == (length == 6)
