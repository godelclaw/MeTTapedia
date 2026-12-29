"""Directly compare the exact threshold with tiny exhaustive instances."""
from fractions import Fraction
from itertools import product


def covered(f, mask):
    n = len(f)
    return {f[i] for i in range(n) if mask >> i & 1}


def wins(n, q, k):
    pts = range(n)
    cols = range(1 << n)
    # Exact truth tables, with one column code bit per possible column.
    tests = []
    for d in pts:
        for f in product(range(q), repeat=n):
            tests.append(sum(1 << c for c in cols if not c >> d & 1 or
                             len(covered(f, c ^ (1 << d))) == q))
    # It suffices to retain the inclusion-maximal tables.
    tables = set(tests)
    maximal = [a for a in tables if not any((a | b) == b and a != b for b in tables)]
    # Include the empty column and allow arbitrary repeated columns.
    price = [Fraction(q, c.bit_count()) if c else Fraction() for c in cols]
    light = solved = total = 0
    for family in product(cols, repeat=k):
        total += 1
        request = 0
        for c in family:
            request |= 1 << c
        direct = any(t & request == request for t in maximal)
        solved += direct
        for d in pts:
            active = sorted([c for c in family if c >> d & 1], key=int.bit_count)
            if sum(price[c] for c in active) >= 1:
                continue
            assert direct
            f = [0] * n
            used = {d}
            for c in active:
                avail = [i for i in pts if i not in used and c >> i & 1]
                assert len(avail) >= q
                for a, i in enumerate(avail[:q]):
                    f[i] = a
                    used.add(i)
            assert all(len(covered(f, c ^ (1 << d))) == q for c in active)
            light += 1
            break
    assert (total == solved) == (n > k * q) == (light == total)
    return total, solved, light


if __name__ == "__main__":
    data = [wins(n, q, k) for n in range(6) for q in range(1, 5) for k in range(4)]
    print(len(data), "dimensions")
    print(tuple(map(sum, zip(*data))), "total, solvable, light-point sufficient")
