"""Source counts and affine ranks for optimal shared-variable constructions."""

from itertools import product

from check_block_trees import combine, price, tables, trees
from priority import Basis


def projection(c, q, s, word):
    """OR of q AND-pairs and c-2q singletons. Use s independent guards."""
    bits = iter(word)
    outputs = []
    controls = []
    for i in range(q):
        a,b = next(bits), next(bits)
        r = next(bits) if i < s else 1 - (a & b)
        controls.extend([a,b,r])
        mask = ((1-a) | ((1-b) << 1)) << (2*i)
        outputs.append((mask or -2) if r else -1)
    for i in range(2*q, c):
        r = next(bits)
        controls.append(r)
        outputs.append(1 << i if r else -1)
    assert next(bits, None) is None
    result = -1
    for value in outputs:
        result = combine(1, result, value, 0)
    return result, controls


def rank(rows, p):
    b = Basis(p)
    return sum(b.add([1] + list(row)) for row in rows)


def test_frontier():
    cases = assignments = 0
    for c in range(2, 11):
        for q in range(1, c//2+1):
            for s in range(1, q+1):
                m = c+s
                n = 3*s + 4*(q-s) + c-2*q
                assert n+m == 2*(c+q)
                first, last = {}, {}
                raw = {}
                for word in product(range(2), repeat=m):
                    result, controls = projection(c, q, s, word)
                    first.setdefault(result, controls)
                    last[result] = controls
                    raw.setdefault(result, word)
                    assignments += 1
                assert set(first) == {-2, -1} | set(range(1, 1 << c))
                for p in (2, 3, 5):
                    assert rank(first.values(), p) == rank(last.values(), p) == c+q+1
                    assert rank(raw.values(), p) <= m+1
                cases += 1
    print("boundary constructions", cases, "source assignments", assignments)


def split(table, bit):
    """Replace one guard by the conjunction or disjunction of two raw bits."""
    for gate in (0, 1):
        for m in range(2):
            new = {}
            for x in range(2*len(table)):
                b = (x >> bit) & 1
                t = (x >= len(table)) ^ m
                trigger = b & t if gate == 0 else b | t
                old = (x % len(table)) ^ ((b ^ trigger) << bit)
                new[x] = table[old]
            yield new


def identifications(indices, words):
    for k in indices:
        for i in indices:
            if k <= i:
                continue
            for b in range(2):
                kept = [x for x in words if ((x >> k) ^ (x >> i) ^ b) & 1 == 0]
                yield indices - {k}, kept


def check_table(c, table):
    """Split one guard. Identify the new input with a previous one.

    Then try all further identifications, of either sign, along
    branches that still see all outcomes.
    """
    minimum = len(table).bit_length()-1
    assert 1 << minimum == len(table)
    seen = tight = below = 0
    for i in range(minimum):
        for z in split(table, i):
            for b in range(2):
                for j in range(minimum):
                    keep = [x for x in z if ((x >> j) ^ (x >> minimum) ^ b) & 1 == 0]
                    seen += 1
                    if len({z[x] for x in keep}) < (1 << c)+1:
                        continue
                    for rest, rows in identifications(set(range(minimum)), keep):
                        if len({z[x] for x in rows}) < (1 << c)+1:
                            continue
                        assert len(rest) == minimum - 1
                        tight += 1
                        for sources, smaller in identifications(rest, rows):
                            assert len({z[x] for x in smaller}) < (1 << c)+1
                            if len(sources) >= c+1:
                                below += 1
    return seen, tight, below


def test_reuse():
    tests = []
    for c in range(2, 5):
        for t in trees(c):
            for mask, table in tables(t):
                if mask == 3 and len(table) == 1 << price(t):
                    tests.append(check_table(c, table))
    table = [projection(6, 3, 3, word)[0] for word in product(range(2), repeat=9)]
    tests.append(check_table(6, table))
    seen, tight, below = map(sum, zip(*tests))
    assert tight > 0 and below > 0
    print("first links", seen, "tight double links", tight,
          "failed third links above counting threshold", below)


if __name__ == "__main__":
    test_frontier()
    test_reuse()
