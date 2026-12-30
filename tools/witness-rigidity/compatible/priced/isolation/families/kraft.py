"""Direct truth tables for prime terms, the Kraft sum and its equality cases."""
from itertools import combinations, product


def main():
    n = 4
    words = range(1 << n)
    all_words = (1 << len(words)) - 1
    covers = [all_words]
    for e in words:
        truth = sum(1 << t for t in words if t & e)
        covers += [m & truth for m in covers]
    primes = {}
    for m in set(covers):
        primes[m] = [t for t in words if m >> t & 1 and
                     all(not m >> (t ^ i) & 1 for i in [1, 2, 4, 8] if t & i)]
    equality = tight = comparisons = 0
    for g, m in enumerate(covers):
        edges = [e for e in words if g >> e & 1]
        a = max([1] + [e.bit_count() for e in edges])
        for t in words:
            assert any(r & t == r for r in primes[m]) == bool(m >> t & 1)
        w = sum(a ** (n - t.bit_count()) for t in primes[m])
        matching = all(e.bit_count() == a for e in edges) and all(
            not e & f for e, f in combinations(edges, 2))
        assert w <= a ** n and (w == a ** n) == matching
        equality += matching
        for e in edges:
            shorter = primes[covers[g ^ (1 << e)]]
            assert w <= sum(a ** (n - t.bit_count()) for t in shorter)
            comparisons += 1
        for e, f in combinations(edges, 2):
            s = (e & f).bit_count()
            bound = (a ** 2 - s * (a - s)) * a ** (n - 2)
            assert w <= bound
            tight += bool(s and w == bound)
        for b in range(n + 1):
            count = sum(t.bit_count() <= b for t in primes[m])
            assert count <= a ** b
            if a > 1:
                assert (count == a ** b) == (matching and len(edges) == b)
    for a, b in product(range(1, 6), range(6)):
        # Product construction on b disjoint a-element rows.
        paths = {sum(1 << (i * a + j) for i, j in enumerate(p))
                 for p in product(range(a), repeat=b)}
        assert len(paths) == a ** b and all(x.bit_count() == b for x in paths)
    print(len(covers), "hypergraphs", equality, "equalities",
          comparisons, "deletions", tight, "tight overlaps")


if __name__ == "__main__":
    main()
