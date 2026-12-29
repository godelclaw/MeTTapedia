"""Direct tests of strict price improvements and tight families in products."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "coupling"))
from product import laws, prices, relax, subsets


def sets(rows):
    price, maximal = prices(rows)
    tight = {frozenset(u) for u in maximal}
    atoms = {u for u in tight if not any(t < u for t in tight)}
    forced = {}
    for i in range(len(rows)):
        choices = [t for t in tight if i in t]
        forced[i] = frozenset.intersection(*choices) if choices else frozenset()
    return price, atoms, forced, tight | {frozenset()}


def improvements():
    trials = baseline = multiple = 0
    for n, m in ((2, 3), (3, 3), (4, 3)):
        for r in laws(n, m):
            price, atoms, _, _ = sets(r)
            if price == Fraction(n, m):
                assert prices((frozenset(range(m)),)*n)[0] == price
                baseline += 1
                continue
            missing = tuple((i, j) for i in range(n) for j in range(m) if j not in r[i])
            edits = next(e for e in subsets(missing) if prices(relax(r, *e))[0] < price)
            assert len(edits) == len(atoms)
            multiple += len(edits) > 1
            trials += 1
    print(trials, "improvable,", baseline, "at baseline,", multiple, "need several edits")
    assert multiple


def rectangles():
    trials = non_rectangles = 0
    identity = tuple(frozenset([i]) for i in range(3))
    for left, right in product(laws(2, 3), (*laws(3, 2), identity)):
        rows = [frozenset(3*i+j for i in u for j in v) for u, v in product(left, right)]
        _, a, f, t = sets(left)
        _, b, g, u = sets(right)
        _, c, h, v = sets(rows)

        def rect(p, q):
            return frozenset(3*i+j for i in p for j in q)

        assert c == {rect(i, j) for i, j in product(a, b)}
        assert h == {3*i+j: rect(f[i], g[j]) for i in f for j in g}
        assert len(c) == len(a)*len(b)
        for mask in subsets(range(6)):
            r = frozenset(mask)
            cols = [frozenset(i for i in range(2) if 3*i+j in r) for j in range(3)]
            lines = [frozenset(j for j in range(3) if 3*i+j in r) for i in range(2)]
            assert (r in v) == (all(p in t for p in cols) and all(q in u for q in lines))
            trials += 1
            if r in v and rect({x//3 for x in r}, {x%3 for x in r}) != r:
                non_rectangles += 1
    print(trials, "slice tests,", non_rectangles, "tight nonrectangles")
    assert non_rectangles


if __name__ == "__main__":
    improvements()
    rectangles()
