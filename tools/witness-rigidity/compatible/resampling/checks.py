"""Direct resampling checks for ternary observations."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import log


def geometry_of(n):
    v = tuple(product(range(3), repeat=n))
    where = {x: j for j, x in enumerate(v)}
    diff = [[where[tuple((a - b) % 3 for a, b in zip(x, y))] for y in v] for x in v]
    mon = [tuple(x[i] * x[j] for i in range(n) for j in range(i, n)) for x in v]
    return v, where, diff, mon


def quadratic(geometry, coeff):
    v, where, diff, mon = geometry
    f = [where[tuple((a + sum(b*c for b, c in zip(row, m))) % 3 for a, row in zip(x, coeff))]
         for x, m in zip(v, mon)]
    rows = [frozenset(j for j in range(len(v)) if
                      diff[f[diff[i][diff[0][j]]]][f[i]] == f[j]) for i in range(len(v))]
    return f, rows


def inspect(geometry, coeff):
    v, _, diff, _ = geometry
    f, rows = quadratic(geometry, coeff)
    k = list(map(len, rows))
    counts = [len({f[j] for j in row}) for row in rows]
    size, n, edges = len(v), len(set(f)), sum(k)
    lengths = [3**i for i in range(len(coeff) + 1)]
    dims = [lengths.index(m) for m in k]
    u = Fraction(sum(a*b for a, b in zip(k, dims)), edges)
    t = sum(a*log(b) for a, b in zip(k, counts))/edges
    ell = 0
    common = change = Fraction(0)
    joint = Counter()
    for x, row in enumerate(rows):
        by_output = defaultdict(list)
        for y in row:
            by_output[f[y]].append(y)
        for group in by_output.values():
            ell += len(group)*log(len(group))/edges
            p = Fraction(1, edges*len(group))
            for y, z in product(group, repeat=2):
                w = diff[y][z]
                assert w in row
                joint[x, w] += p
                common += p*lengths.index(len(rows[y] & rows[z]))
                change += p*dims[w]
    assert sum(joint.values()) == 1
    assert [sum(joint[x, w] for w in row) for x, row in enumerate(rows)] == [
        Fraction(a, edges) for a in k]
    dist = Counter()
    for (_, w), p in joint.items():
        dist[w] += p
    assert edges * max(dist.values()) <= n*n
    assert sum(counts) <= n*n
    assert size*size <= edges*n
    assert ell + t + 1e-10 >= u*log(3)
    assert 2*common*log(3) + 1e-10 >= 5*u*log(3) - log(edges) - 2*t
    sig = (tuple(sorted(Counter(f).values())), tuple(sorted(k)))
    return sig, u, change, common, dist


def lift(q):
    def sub(v, w):
        return tuple((a - b) % q for a, b in zip(v, w))

    def add(v, w):
        return tuple((a + b) % q for a, b in zip(v, w))

    def outputs(v):
        x, t, z, s = v
        both = ((z + x*x) % q, s, s*x % q, s*t % q, s*z % q)
        return (((1 + t)*x % q, t) + both, ((1 + x)*t % q, x) + both)

    def partition(vs, f):
        cells = defaultdict(set)
        for v in vs:
            cells[f(v)].add(v)
        return {frozenset(c) for c in cells.values()}

    def rename(v):
        x, t, z, s = v
        return (t, x, (z + x*x - t*t) % q, 0) if not s else v

    v = tuple(product(range(q), repeat=4))
    f, g = (dict(zip(v, labels)) for labels in zip(*map(outputs, v)))
    zero = (0,)*7
    for u in v:
        kernel = set()
        for w in v:
            a = add(u, w)
            polar = sub(sub(f[a], f[u]), f[w])
            assert polar == sub(sub(g[a], g[u]), g[w])
            if polar == zero:
                kernel.add(w)
        permute = u[0] == u[1] == u[3] == 0
        relabel = {a: rename(a) if permute else a for a in kernel}
        assert set(relabel.values()) == kernel
        assert all(relabel[relabel[a]] == a for a in kernel)
        assert partition(kernel, lambda a: f[relabel[a]]) == partition(kernel, g.get)

    tested = 0
    for table, price in [(f, q*(q-1)+1), (g, q)]:
        classes = partition(v, table.get)
        assert Counter(map(len, classes)) == {1: q**4 - q**2, q: q}
        probes = {}
        for cell in classes:
            tags = set()
            for a, b in product(cell, repeat=2):
                change = sub(a, b)
                tags.add(change)
                if a == b:
                    continue
                for t in v:
                    answer = sub(table[add(a, t)], table[add(b, t)])
                    assert probes.setdefault((change, t), answer) == answer
                    tested += 1
            if len(cell) == q:
                t = (0, 0, 0, 1)
                answers = {sub(table[add(a, t)], table[add(b, t)])
                           for a, b in product(cell, repeat=2)}
                assert len(tags) == len(answers) == price
        assert len({d for d, _ in probes}) == price-1
    print(q, len(v), "contexts,", tested, "updates on unequal pairs")


def main():
    grid = geometry_of(2)
    signatures = set()
    for c in product(product(range(3), repeat=3), repeat=2):
        sig, *_ = inspect(grid, c)
        signatures.add(sig)
    assert len(signatures) == 14

    grid = geometry_of(3)
    a = (0, 1, 0, 0, 0, 0)
    zero = (0,)*6
    f = inspect(grid, (a, zero, (1, 0, 0, 0, 0, 0)))
    g = inspect(grid, (a, zero, (0, 0, 0, 1, 0, 0)))
    assert f[:2] == g[:2]
    assert f[1:4] == (Fraction(15, 7), Fraction(59, 21), Fraction(19, 9))
    assert g[1:4] == (Fraction(15, 7), Fraction(61, 21), Fraction(15, 7))
    assert len(f[-1]) == 7 and len(g[-1]) == 3
    print("729 ternary planes, 14 signatures, two three-trit controls")
    for q in (3, 5):
        lift(q)


if __name__ == "__main__":
    main()
