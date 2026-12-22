"""Finite checks for the mixed family and two sharpness controls."""

from collections import Counter
from itertools import product

F = range(3)
LETTERS = tuple(product(F, repeat=2))
SIGNS = tuple((x, y) for x, y in LETTERS if x)


def rank(columns):
    pivots = {}
    for v in columns:
        w = [a % 3 for a in v]
        for j, a in enumerate(w):
            if a == 0:
                continue
            if j not in pivots:
                pivots[j] = [(a * b) % 3 for b in w]
                break
            w = [(b - a * c) % 3 for b, c in zip(w, pivots[j])]
    return len(pivots)


def add(p, q):
    return tuple(((x + u) % 3, (y + v) % 3) for (x, y), (u, v) in zip(p, q))


def sub(a, b):
    return tuple((u - v) % 3 for u, v in zip(a, b))


def legal(p):
    return all(x or not y for x, y in p)


def mixed(p):
    u = sum(y for _, y in p[:3]) % 3
    v = (p[0][1] - p[1][1]) % 3
    return (u, v) + tuple((y*y - x*x + u*v) % 3 for x, y in p)


def separation(m):
    outputs = [set(), set()]
    for p in product(LETTERS, repeat=m):
        y = mixed(p)
        outputs[legal(p)].add(y)
    assert outputs[0].isdisjoint(outputs[1])
    # Both words agree on every additive projection of the output.
    a = ((1, 0),) * 3 + ((0, 0),) + ((1, 0),) * (m-4)
    b = ((0, 0),) * 3 + ((0, 1),) + ((0, 0),) * (m-4)
    assert legal(a) and not legal(b)
    assert sub(mixed(b), mixed(a)) == (0, 0) + (1,) * m
    return len(outputs[1])


def audit(m):
    zero = ((0, 0),) * m
    columns = tuple(zero[:i] + (e,) + zero[i+1:]
                    for i in range(m) for e in ((1, 0), (0, 1)))
    terms = [mixed(e) for e in columns]
    counts = Counter()
    for c in product(SIGNS, repeat=m):
        base = mixed(c)
        jac = []
        # With mixed(0) = 0, the formal derivative is P(c+h)-P(c)-P(h)+L(h).
        # The first two outputs are linear and the remaining ones homogeneous.
        for j, value in enumerate(terms):
            jac.append(value[:2] + sub(sub(mixed(add(c, columns[j])), base), value)[2:])
        a = rank(jac)
        hidden = []
        for i, (x, y) in enumerate(c):
            r, v = jac[2*i:2*i+2]
            radial = tuple((x*s+y*t) % 3 for s, t in zip(r, v))
            if not any(radial) or not any(v):
                hidden.append(i)
        counts[a, tuple(hidden)] += 1
    assert counts == {(m+2, tuple(range(3, m))): 6**m}
    # At the horizontal centre the last m-3 vertical axes have
    # pairwise zero polar and linearly independent quadratic values.
    free = columns[7::2]
    assert rank([mixed(h) for h in free]) == m-3
    for i, h in enumerate(free):
        for k in free[:i]:
            assert not any(sub(sub(mixed(add(h, k)), mixed(h)), mixed(k)))
    n = separation(m)
    old = 3**(m-2) * 5**2
    new = 3 * 4**(m-3) * 5**2
    assert old <= (2**m-1)*(2**m-2)+1
    assert 4**m <= new <= n*n
    assert new+n <= n*n+2**(m-3)
    print('sites', m, 'centres', sum(counts.values()), 'legal outputs', n,
          'linear', old, 'combined', new, 'target', 4**m)


def controls():
    def coupled(x, y, z):
        u, v = x + z, y + z
        return u*u % 3, v*v % 3, u*v % 3

    assert rank([coupled(1, 0, 0), coupled(0, 1, 0), coupled(0, 0, 1)]) == 3
    assert len({coupled(*p) for p in product(F, repeat=3)}) == 5
    totals = Counter()
    for a, b, c, d in product(F, repeat=4):
        values = {((x*x+a*x+b*y) % 3, (y*y+c*x+d*y) % 3)
                  for x, y in product(F, repeat=2)}
        totals[len(values)] += 1
    assert min(totals) == 4 and sum(totals.values()) == 81
    print('two squares with linear mixing', sorted(totals.items()))


if __name__ == '__main__':
    controls()
    audit(5)
