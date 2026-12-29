"""Compare exact edit budgets on product rows by independent cut enumeration."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod

from reach import paths, support
from curve import laws, profile, subsets


def columns(rows, m):
    return [sum(1 << x for x, row in enumerate(rows) if z in row)
            for z in range(m)]


def tensor(cols, n, p):
    def expand(c):
        return sum(1 << j for j, x in enumerate(product(range(p), repeat=n))
                   if all(a & (1 << i) for a, i in zip(c, x)))
    return {z: expand(c) for z, c in product_keys(cols, n)}


def product_keys(cols, n):
    for z in product(range(len(cols)), repeat=n):
        yield z, tuple(cols[i] for i in z)


def maximum_cuts(base, k):
    best = None
    cuts = []
    # Exclude an arbitrary subset of offers. Keep every request
    # without a neighbor in that subset. Ignore the additive constant.
    for missing in subsets(tuple(base)):
        touched = 0
        for z in missing:
            touched |= base[z]
        loss = k*len(missing) - touched.bit_count()
        if best is None or loss > best:
            best, cuts = loss, []
        if loss == best:
            cuts.append((missing, touched))
    return cuts


def coverage(cuts, changes):
    return sum(1 << i for i, (missing, touched) in enumerate(cuts)
               if any(changes.get(z, 0) & ~touched for z in missing))


def indexed(cuts, variants):
    all_cuts = (1 << len(cuts)) - 1
    best = {0: 0}
    for z, choices in variants.items():
        prev = list(best.items())
        for col in choices:
            mask = coverage(cuts, {z: col})
            if mask:
                for s, d in prev:
                    key = mask | s
                    best[key] = min(best.get(key, d+1), d+1)
    return best.get(all_cuts)


def shared(cuts, options):
    for size, edited in options:
        if coverage(cuts, edited) == (1 << len(cuts)) - 1:
            return size


def patterns(rows, new, m, n, k):
    _, w = profile(rows, m)
    p = support(rows, w)
    price = {x: prod(w[i] for i in x) for x in product(range(m), repeat=n)}
    best = {}
    for e in subsets(tuple(range(m))):
        edges = {(a, b) for r, a in p for b in rows[r] | (new[r] & set(e))}
        for point in paths(edges, m):
            best.setdefault(point, len(e))
    candidates = []
    lines = []
    for move in product(best, repeat=n):
        a, b = zip(*move)
        if price[a] > k > price[b]:
            d = sum(best[t] for t in move)
            candidates.append(d)
            if sum(i != j for i, j in move) == 1:
                lines.append(d)
    return min(candidates, default=None), min(lines, default=None)

def compare(rows, new, m, n, tests):
    p = len(rows)
    a, b = columns(rows, m), columns(new, m)
    base = tensor(a, n, p)
    variants = {z: [] for z in base}
    expanded = tensor(a+b, n, p)
    for i in range(n):
        for z, col in expanded.items():
            if all((t >= m) == (j == i) for j, t in enumerate(z)):
                variants[tuple(t % m for t in z)].append(col)
    options = [(len(e), tensor([v if i in e else a[i] for i, v in enumerate(b)], n, p))
               for e in subsets(tuple(range(m)))]
    for k in tests:
        cuts = maximum_cuts(base, k)
        c = indexed(cuts, variants)
        g = shared(cuts, options)
        d, line = patterns(rows, new, m, n, k)
        assert c == d
        if c is None:
            assert g is line is None
        else:
            assert g == c or (g, c) == (1, 2)
            assert c <= 2 or line == c
        yield c, g, line


def check():
    results = Counter()
    cols = list(laws(1, 2))
    for rows in laws(3, 2):
        for new in product(*[[t for t, in cols if row <= t] for row in rows]):
            results.update(compare(rows, new, 2, 2, [1, F(3, 2), 2, 3]))
    for rows in laws(2, 3):
        cols = list(laws(1, 3))
        for new in product(*[[t for t, in cols if row <= t] for row in rows]):
            results.update(compare(rows, new, 3, 2, [F(1, 2), 1, 2]))
    rows = tuple(map(frozenset, ({0}, {0}, {1}, {2})))
    new = (frozenset({0, 1}), *rows[1:])
    assert list(compare(rows, new, 3, 2, [2])) == [(2, 1, None)]
    rows = tuple(map(frozenset, ({0}, {0}, {1}, {2}, {3, 4})))
    new = tuple(row | {i} if i in (1, 2, 3) else row for i, row in enumerate(rows))
    assert list(compare(rows, new, 5, 1, [1])) == [(3, 3, 3)]
    print(sum(results.values()), "comparisons (indexed, shared, line)", results)
    print("extra controls (2,1,None), (3,3,3)")


if __name__ == "__main__":
    check()
