"""Direct tests of the normal form in the original two-trit coordinates."""

from collections import Counter
from itertools import combinations_with_replacement, product


def vectors(n):
    return product(range(3), repeat=n)


def good(x):
    return all((a, b) not in ((1, 2), (2, 1)) for a, b in zip(x[::2], x[1::2]))


def score(x, t):
    return tuple(((a - c*(a+b))**2 - (a+b)**2) % 3
                 for a, b, c in zip(x[::2], x[1::2], t))


def marks():
    for m in range(5):
        points = list(vectors(2*m))
        expected = 0
        for t in vectors(m):
            fibres = Counter()
            pos = set()
            for x in points:
                y = score(x, t)
                assert good(x) == (1 not in y)
                if good(x):
                    pos.add(y)
                fibres[y] += 1
            assert len(pos) == 2**m and len(fibres) == 3**m
            for y, count in fibres.items():
                assert count == 5**y.count(0) * 2**(m-y.count(0))
            expected += len(points)
        print("length, input and shear pairs", m, expected)


def mutations():
    # Test every single linear or quadratic coefficient change for m = r = 3.
    m = 3
    points = list(vectors(2*m))
    trits = range(2*m)
    monomials = [(i,) for i in trits] + list(combinations_with_replacement(trits, 2))
    hits = Counter()
    seen = 0
    for t in vectors(m):
        rows = [(x, good(x), score(x, t)) for x in points]
        for mon in monomials:
            data = [(x[mon[0]] * (x[mon[1]] if len(mon) == 2 else 1), g, y)
                    for x, g, y in rows]
            for i, a in product(range(m), (1, 2)):
                seen += 1
                pos, neg = set(), set()
                for z, g, y in data:
                    u = y[:i] + ((y[i] + a*z) % 3,) + y[i+1:]
                    (pos if g else neg).add(u)
                    if u in (neg if g else pos):
                        break
                else:
                    assert len(pos) == 2**m
                    assert len(mon) == 2 and mon[0]//2 == mon[1]//2
                    hits[mon] += 1
    print("mutations, separators", seen, sum(hits.values()))
    print("surviving perturbations by monomial", sorted(hits.items()))
    assert seen == 4374 and sum(hits.values()) == 243


def extra_output():
    # Without the dimension hypothesis a single extra output can mix two sites.
    for m in (2, 3, 4):
        t = (0,)*m
        pos, neg = set(), set()
        for x in vectors(2*m):
            y = score(x, t) + ((x[0]*x[2]+x[0]) % 3,)
            (pos if good(x) else neg).add(y)
        assert pos.isdisjoint(neg)
        assert len(pos) > 2**m
        print("length, legal outputs with one extra reading", m, len(pos))


if __name__ == "__main__":
    marks()
    mutations()
    extra_output()
