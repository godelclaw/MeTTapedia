"""Direct threshold and subfamily checks. Standard Python 3.10+, assertions enabled."""

from itertools import combinations, permutations, product


def subsets(s):
    return [frozenset(a) for k in range(len(s) + 1) for a in combinations(s, k)]


def check(matrix, prices, budgets, le):
    """Enumerate all threshold observations separately from private tests."""
    rows = range(len(matrix))
    cols = range(len(matrix[0]))
    menus = subsets(rows)
    reports = {
        s: tuple(any(matrix[i][j] and le(prices[i][j], b) for i in s)
                 for j in cols for b in budgets)
        for s in menus
    }
    forced = set()
    for s in menus:
        covers = [d for d in menus if d <= s and reports[d] == reports[s]]
        minimum = min(map(len, covers))
        private = all(any(matrix[i][j] and all(
            not matrix[h][j] or not le(prices[h][j], prices[i][j])
            for h in s if h != i) for j in cols) for i in s)
        assert private == (minimum == len(s))
        if private:
            forced.add(s)
        assert minimum == min(len(d) for d in forced if d in covers)
        assert max(min(len(d) for d in menus if d <= t and reports[d] == reports[t])
                   for t in menus if t <= s) == max(len(t) for t in forced if t <= s)
    return forced


def rounds(matrix, s):
    k = 0
    while s:
        exposed = set()
        for col in zip(*matrix):
            hit = {i for i in s if col[i]}
            if len(hit) == 1:
                exposed.update(hit)
        if not exposed:
            return None
        s = s - exposed
        k += 1
    return k


def ordered():
    rows = range(3)
    menus = subsets(rows)
    for matrix in product(list(product((0, 1), repeat=3)), repeat=3):
        best = {}
        for price in product(rows, repeat=3):
            forced = check(matrix, [(p,) * 3 for p in price], rows, int.__le__)
            for s in forced:
                n = len({price[i] for i in s})
                best[s] = min(best.get(s, 4), n)
        for s in menus:
            assert best.get(s) == rounds(matrix, s)
            # Directly enumerate triangular submatrices of all sizes.
            triangle = any(all(matrix[i][y[a]] and all(not matrix[i][b] for b in y[a+1:])
                               for a, i in enumerate(w))
                           for w in permutations(s) for y in permutations(rows, len(s)))
            assert triangle == (s in best)
    print("512 supports, all 27 static prices, all menus and triangular patterns")


def partial():
    # The four-element Boolean lattice. The middle two prices are incomparable.
    def le(a, b):
        return a & b == a

    for matrix in product(list(product((0, 1), repeat=2)), repeat=2):
        for p, q in product(list(product(range(4), repeat=2)), repeat=2):
            check(matrix, (p, q), range(4), le)
    print("16 supports, all 256 context-dependent Boolean lattice prices, all menus")


if __name__ == "__main__":
    ordered()
    partial()
