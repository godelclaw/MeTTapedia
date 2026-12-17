"""Finite tests of shared ternary corrections, including deliberately bad inputs."""
from itertools import combinations, product
from endpoint import eliminate


def equations(x, y, w, h):
    a = tuple(((1+h)*z-u*u) % 3 for u, z in zip(x, w, strict=True))
    b = tuple((v*(1+h-z)) % 3 for v, z in zip(y, w, strict=True))
    return a + b + ((h-sum(w)**2) % 3,)


def auxiliary(x):
    h = sum(a*a for a in x)**2 % 3
    return tuple(a*a*(1+h) % 3 for a in x) + (h,)


def exact(m):
    vectors = list(product(range(3), repeat=m))
    zero = (0,)*(2*m+1)
    singles = [[] for _ in range(m)]
    total = 0
    for x, y in product(vectors, repeat=2):
        ws = [w+(h,) for w in vectors for h in range(3) if equations(x, y, w, h) == zero]
        valid = all(a or not b for a, b in zip(x, y, strict=True))
        assert ws == ([auxiliary(x)] if valid else [])
        total += len(ws)
        if ws and x.count(0) == m-1:
            singles[next(i for i, t in enumerate(x) if t)].append(x+y+ws[0])
    assert total == 7**m
    rows = []
    for i, j in combinations(range(m), 2):
        for p, q in product(singles[i], singles[j]):
            r = tuple((u+v) % 3 for u, v in zip(p, q, strict=True))
            x, y = r[:m], r[m:2*m]
            assert auxiliary(x) == r[2*m:-1]+(1,)
            z = equations(x, y, r[2*m:-1], r[-1])
            assert z == tuple(2*int(t in (i, j)) for t in range(m))+y+(1,)
            rows.append(z)
    rank = len(eliminate(list(map(list, rows)), 2*m+1))
    print(m, total, len(rows), rank)
    assert rank == [0, 0, 3, 6][m]


def four():
    # The formal letters form a basis. Every quadratic vanishing on them
    # and at zero is a linear combination of X_i^2-X_i and X_i X_j.
    a, b, c, d = (tuple(int(i == j) for j in range(4)) for i in range(4))

    def vec(*terms):
        return tuple(sum(t*x[i] for t, x in terms) % 3 for i in range(4))

    def output(x):
        return tuple(x[i]*x[j] - int(i == j)*x[i] for i in range(4) for j in range(i+1))

    def polar(x, y):
        return tuple((u-v-w) % 3 for u, v, w in zip(output(vec((1, x), (1, y))),
                                                       output(x), output(y), strict=True))

    p, t = vec((1, c), (-1, a)), vec((1, d), (-1, b))
    v, r = vec((-1, p), (-1, t)), vec((1, p), (-1, t))
    s = vec((-1, a), (-1, b))
    w = vec((1, b), (-1, a), (1, r))
    rhs = tuple((y-x) % 3 for x, y in zip(polar(v, s), polar(r, w), strict=True))
    assert rhs == tuple(x % 3 for x in output(v))
    assert rhs != tuple((-x) % 3 for x in polar(v, s))
    assert rhs != polar(r, w)


def triangles(n):
    """Enumerate all proportional labels and all symmetric edge matrices."""
    edges = list(combinations(range(n), 2))
    feasible = 0
    low = n
    for diagonal in product((1, 2), repeat=n):
        choices = [set(range(3)) - {diagonal[i], diagonal[j]} for i, j in edges]
        for colors in product(*choices):
            a = [[0]*n for _ in range(n)]
            for i, t in enumerate(diagonal):
                a[i][i] = t
            for (i, j), t in zip(edges, colors, strict=True):
                a[i][j] = a[j][i] = t
            if any((diagonal[i]-a[i][j]-a[i][k]+a[j][k]) % 3 == 0
                   for i in range(n) for j, k in edges if i not in (j, k)):
                continue
            for v in (1, 2):
                block = {a[i][j] for i, j in edges if diagonal[i] == diagonal[j] == v}
                assert len(block) <= 1
            feasible += 1
            # Include the common correction column.
            rank = len(eliminate([row+[1] for row in a], n+1))
            low = min(low, rank)
            assert rank >= n-1
    print(n, feasible, low)
    if n == 4:
        assert low == 3


if __name__ == '__main__':
    four()
    print('sites, accepted, mixed pairs, rank')
    for size in range(4):
        exact(size)
    print('sites, feasible scalar matrices, minimum augmented rank')
    for size in range(1, 7):
        triangles(size)
