"""Cross-check tight sets, quotas and polynomial interpolation on small grids."""

from itertools import combinations, product
from math import comb, prod


def subsets(n):
    return range(1 << n)


def selected(mask, rows):
    return [v for i, v in enumerate(rows) if mask >> i & 1]


def rank(rows, p):
    pivots = {}
    for row in rows:
        v = list(row)
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in pivots:
                pivots[i] = [x * pow(v[i], -1, p) % p for x in v]
                break
            v = [(x - v[i] * y) % p for x, y in zip(v, pivots[i])]
    return len(pivots)


def span(mask):
    basis = {0}
    for v in selected(mask, range(8)):
        basis |= {x ^ v for x in basis}
    return basis


def tight_sets():
    # Offers of at most two vectors in a three-dimensional binary space.
    offers = [s for s in subsets(8) if s.bit_count() <= 2]
    spaces = [span(s) for s in subsets(8)]
    vectors = list(product(range(2), repeat=3))
    independent = {row for row in product(range(8), repeat=3)
                   if rank([vectors[v] for v in row], 2) == 3}
    count = valid = extensions = 0
    for a in product(offers, repeat=3):
        count += 1
        sets = [spaces[(a[0] if s & 1 else 0) |
                       (a[1] if s & 2 else 0) |
                       (a[2] if s & 4 else 0)] for s in subsets(3)]
        slack = [len(t).bit_length() - 1 - s.bit_count() for s, t in enumerate(sets)]
        choices = [row for row in product(*(selected(m, range(8)) for m in a))
                   if row in independent]
        assert bool(choices) == (min(slack) >= 0)
        if not choices:
            continue
        valid += 1
        for i in range(3):
            largest = 0
            for s in subsets(3):
                if not s >> i & 1 and slack[s] == 0:
                    largest |= s
            assert slack[largest] == 0
            allowed = set(selected(a[i], range(8))) - sets[largest]
            assert allowed == {row[i] for row in choices}
            extensions += a[i].bit_count()
    print("offer families, feasible families, prescribed choices", count, valid, extensions)


def labels():
    # Two rank-two spaces. Rows are one of two unit vectors.
    unit = [(1, 0), (0, 1)]
    ranks = [[rank(selected(s, rows), 3) for s in subsets(4)]
             for rows in product(unit, repeat=4)]
    cases = 0
    for r, t in product(ranks, repeat=2):
        attained = {s.bit_count() for s in subsets(4)
                    if r[s] == s.bit_count() and t[15 ^ s] == 4 - s.bit_count()}
        for p, q in product(range(5), repeat=2):
            cap = all(s.bit_count() <= min(r[s], p) + min(t[s], q) for s in subsets(4))
            assert cap == any(i <= p and 4 - i <= q for i in attained)
            cases += 1
    print("assignment and quota comparisons", cases)


def evaluation(grid, degree):
    powers = [a for a in product(*(range(len(g)) for g in grid)) if sum(a) <= degree]
    return [tuple(prod(t ** k for t, k in zip(x, a)) % 3 for a in powers)
            for x in product(*grid)]


def interpolation():
    signs, trits = (1, 2), (0, 1, 2)
    cases = 0
    for grid in ((signs,) * 3, (signs, trits), (trits,) * 2):
        n = prod(map(len, grid))
        full = (1 << n) - 1
        data = []
        for d in range(sum(len(g) - 1 for g in grid) + 1):
            rows = evaluation(grid, d)
            active = {s for s in subsets(n) if rank(selected(s, rows), 3) == s.bit_count()}
            data.append((len(rows[0]), active))
        for (u, a), (v, b) in product(data, repeat=2):
            sizes = {s.bit_count() for s in a if full ^ s in b}
            assert sizes == set(range(n - v, u + 1))
            cases += n + 1
    print("exact grid quota comparisons", cases)


def probes():
    for n in range(1, 5):
        points = list(product((1, -1), repeat=n))
        tests = list(product(range(3), repeat=n))
        kernels = [{sum(1 << j for j, y in enumerate(points)
                        if sum((a - b) * k for a, b, k in zip(x, y, f)) % 3 == 0)
                    for f in tests} for x in points]
        feasible = [s for s in subsets(len(points))
                    if all(any(s & k == 1 << i for k in row)
                           for i, row in enumerate(kernels) if s >> i & 1)]
        best = max(s.bit_count() for s in feasible)
        assert best == (2, 4, 6, 10)[n - 1]
        print("signs, one reading maximum, degree two maximum",
              n, best, 1 + n + comb(n, 2))


if __name__ == "__main__":
    tight_sets()
    labels()
    interpolation()
    probes()
