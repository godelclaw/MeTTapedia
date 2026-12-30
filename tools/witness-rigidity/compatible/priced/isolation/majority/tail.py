"""Enumerate signed clauses and full truth tables. All probabilities use integers."""

from itertools import combinations, product
from math import prod


def cube(n):
    return [(u, v) for u, v in product(range(2**n), repeat=2) if not u & v]


def fits(term, x):
    u, v = term
    return (u & x) == u and not (v & x)


def audit(n, max_terms, biases):
    shapes = cube(n)
    words = range(2**n)
    checked = equal = high = restricted = 0
    for pins in shapes:
        a, b = pins
        free = n - (a | b).bit_count()
        completions = [x for x in words if fits(pins, x)]
        missing = {x: n - x.bit_count() - b.bit_count() for x in completions}
        prob = {
            k: {x: (4 - k) ** missing[x] * k ** (free - missing[x]) for x in completions}
            for k in biases
        }
        live = {
            t: ((t[0] & ~a).bit_count(), frozenset(x for x in completions if fits(t, x)))
            for t in shapes if not ((t[0] & b) | (t[1] & a))
        }
        for r in range(max_terms + 1):
            for dnf in combinations(shapes, r):
                restricted += 1
                clauses = [live[t] for t in dnf if t in live]
                bad = set(completions).difference(*(c[1] for c in clauses))
                if not bad:
                    continue
                d = min(missing[x] for x in bad)
                widths = sorted((c[0] for c in clauses), reverse=True)[:d]
                assert len(widths) == d
                high += d > 0
                for k, masses in prob.items():
                    miss = sum(masses[x] for x in bad)
                    left = miss * 4 ** sum(widths)
                    right = 4**free * prod(4**w - k**w for w in widths)
                    assert left <= right
                    checked += 1
                    equal += d > 0 and left == right and k in (1, 2, 3)
    print(n, "restrictions and DNFs", restricted, "nontrivial", high,
          "bias checks", checked, "positive-radius interior equalities", equal)


def separation():
    first = [(1 << j, (1 << j) - 1) for j in range(12)]
    assert sum(fits(t, 4095) for t in first) == 1
    for x in range(4096):
        assert sum(fits(t, x) for t in first) == int(x != 0)
    # A heterogeneous disjoint case attains the product bound.
    disjoint = [(1, 0), (6, 0), (56, 0), (960, 0)]
    for k in range(1, 4):
        miss = sum(k**x.bit_count() * (4-k)**(10-x.bit_count())
                   for x in range(1024) if not any(fits(t, x) for t in disjoint))
        assert miss == prod(4**w - k**w for w in (1, 2, 3, 4))


if __name__ == "__main__":
    separation()
    audit(2, 9, range(5))
    audit(3, 4, range(5))
