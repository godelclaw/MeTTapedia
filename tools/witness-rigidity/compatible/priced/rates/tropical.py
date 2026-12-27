"""Direct assignment and threshold checks for small priced menus."""

from collections import Counter
from itertools import combinations, permutations, product
from math import inf
from repeat import tables, tensor, width


def choices(a):
    for p in permutations(range(len(a))):
        s = sum(a[p[i]][i] for i in range(len(p)))
        if s != inf:
            yield s, p


def rank(a):
    for k in range(len(a), 0, -1):
        for rows in combinations(a, k):
            for ix in combinations(range(len(a[0])), k):
                b = [tuple(r[j] for j in ix) for r in rows]
                q = sorted(choices(b))
                if q and (len(q) == 1 or q[0][0] < q[1][0]):
                    return k
    return 0


def check_minor(a):
    c = sorted(choices(a))
    if not c or (len(c) > 1 and c[0][0] == c[1][0]):
        return None
    s, p = c[0]
    # Scale by six for all possible counts of moved positions.
    gap = min(
        (6 * (t - s) // sum(i != j for i, j in zip(p, r)) for t, r in c[1:]), default=6
    )
    b = [[6 * x for x in a[i]] for i in p]
    # Independently search row adjustments on this grid, with first charge zero.
    constraints = [
        (i, j, b[i][i] - b[j][i] + gap) for i in range(3) for j in range(3) if j != i
    ]
    for h, k in product(range(-24, 25), repeat=2):
        u = (0, h, k)
        if all(u[j] - u[i] >= d for i, j, d in constraints):
            assert width([[x + v for x in row] for row, v in zip(b, u)]) == 3
            if len(c) > 1:
                assert any(u[j] - u[i] == d for i, j, d in constraints)
            return gap if len(c) > 1 else inf
    raise AssertionError(a)


def square():
    gaps = Counter()
    observed = Counter()
    for a in tables(3, (0, 1, inf)):
        t = rank(a)
        u = width(a)
        assert u <= t
        observed[u, t] += 1
        g = check_minor(a)
        assert (g is not None) == (t == 3)
        if g is not None:
            gaps[g] += 1
    print("Three by three width and tropical rank", sorted(observed.items()))
    print("Six times optimal margin", sorted(gaps.items()))


def double():
    gains = Counter()
    for a in tables(2, (0, 1, 2, inf)):
        b = tensor(a, a)
        u, v = width(a), width(b)
        r, s = rank(a), rank(b)
        assert u <= r and v <= s and u * u <= v and r * r <= s
        gains[u, r, v, s] += 1
    print("Two by two and its square", sorted(gains.items()))


def prefix():
    a = ((0, 1), (1, 0))
    words = tensor(tensor(a, a), a)
    for k in range(4):
        b = [[e + 4 * (i >> (3 - k)) for e in row] for i, row in enumerate(words)]
        assert width(b) == 2 ** (3 - k)
        assert rank(b) == 8
    print("Prefix charges give widths 8, 4, 2, 1 at constant tropical rank 8")


if __name__ == "__main__":
    square()
    double()
    prefix()
