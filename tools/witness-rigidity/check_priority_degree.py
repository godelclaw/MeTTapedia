"""Check restriction ranks, prescribed ideals and signed substitutions."""

from itertools import product
from math import comb

from priority import Basis, core


def subsets(n):
    for i in range(1 << n):
        yield {j for j in range(n) if (i >> j) & 1}


def contains(x, t):
    return x & t == t


def rank(rows, p):
    b = Basis(p)
    return sum(b.add(row) for row in rows)


def test_ideals():
    words = range(8)
    ideals = [d for d in subsets(8)
              if all(t in d for x in d for t in words if contains(x, t))]
    assert len(ideals) == 20
    count = tight = 0
    for allowed in subsets(8):
        rows = {x: [int(contains(x, t)) for t in sorted(allowed)] for x in words}
        for domain in ideals:
            for p in (2, 3, 5):
                assert rank([rows[x] for x in domain], p) == len(domain & allowed)
            for solution in ideals:
                if not solution <= domain:
                    continue
                count += 1
                wanted = sorted(allowed & domain - solution, key=lambda x: (-x.bit_count(), x))
                # Test closure by direct independence of evaluations at rejected points.
                basis = [rows[x] for x in solution]
                r = rank(basis, 3)
                closed = all(rank(basis + [rows[x]], 3) > r for x in domain - solution)
                obtained = {x for x in domain if not any(contains(x, t) for t in wanted)}
                assert closed == (solution == obtained)
                if closed:
                    tight += 1
                    for k in (1, 2, 3):
                        names = set(range(k * len(wanted)))
                        assert core(names, domain, lambda i, x: contains(x, wanted[i//k]), k) == names
    print("ideal pairs with monomial sets", count, "realizable", tight)


def test_substitutions(n, arity, accepted, q):
    """Enumerate all signed substitutions into n variables, including constants."""
    words = range(1 << n)
    features = [[int(contains(x, t)) for t in words if t.bit_count() <= q] for x in words]
    literals = [0, (1 << len(words))-1]
    for i in range(n):
        pos = sum(1 << x for x in words if x >> i & 1)
        literals.extend((pos, literals[1] ^ pos))
    failures = set()
    for inputs in product(literals, repeat=arity):
        failures.add(sum(1 << x for x in words
                         if sum(((l >> x) & 1) << i for i, l in enumerate(inputs)) not in accepted))
    for mask in failures:
        good = [features[x] for x in words if not (mask >> x) & 1]
        r = rank(good, 3)
        assert all(rank(good + [features[x]], 3) > r for x in words if mask >> x & 1)
    for sat in (0, 1):
        wanted = sorted((t for t in words if sat <= t.bit_count() <= q),
                        key=lambda t: (-t.bit_count(), t))
        assert len(wanted) == sum(comb(n, i) for i in range(q+1)) - sat
        need = [sum(1 << x for x in words if contains(x, t)) for t in wanted]
        assert set(need) <= failures
        for k in (1, 2, 3):
            names = set(range(k * len(need)))
            assert core(names, words, lambda i, x: need[i//k] >> x & 1, k) == names
    print("arity", arity, "degree budget", q, "substitutions", len(literals)**arity,
          "distinct relations", len(failures))


if __name__ == "__main__":
    test_ideals()
    test_substitutions(3, 4, {s for s in range(16) if s.bit_count() % 3 == 0}, 1)
    test_substitutions(3, 5, {4, 11, 14, 23, 24, 30}, 2)
