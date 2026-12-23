"""Exhaustive two-site tests for a flat graph with a required off-site entry."""

from collections import Counter
from itertools import product


def words(n):
    return product(range(3), repeat=n)


def outputs(f):
    good, bad = set(), set()
    for s, y, a, b in words(4):
        target = bad if (s == 0 and y != 0) or (a == 0 and b != 0) else good
        target.add(tuple(t % 3 for t in f(s, y, a, b)))
    return good, bad


def meets_every_direction(good, bad):
    diffs = {tuple((x-y) % 3 for x, y in zip(v, w)) for v in good for w in bad}
    diffs |= {tuple(-x % 3 for x in v) for v in diffs}
    return len(diffs) == 3 ** len(next(iter(good))) - 1


def base(s, y, a, b):
    return s*s, y, a, (b-y)**2


def family(coeff):
    def f(s, y, a, b):
        # Modulo constants and the four fixed outputs, these span the
        # remaining quadratics vanishing in degree two on s=0, b=y.
        u = b-y
        row = s, u, s*y, s*a, s*u, y*u, a*u
        return (*base(s, y, a, b), sum(x*c for x, c in zip(row, coeff)))
    return f


def flat_graphs(f):
    def quad(s, y, a, b):
        x = f(s, y, a, b)
        z = f(-s, -y, -a, -b)
        return all((d+e) % 3 == 0 for d, e in zip(x, z))

    for v, w in product((True, False), repeat=2):
        for row in ([(0, 0)] if v else words(2)):
            for col in ([(0, 0)] if w else words(2)):
                if all(quad(0 if v else i, i if v else row[0]*i+row[1]*j,
                            0 if w else j, j if w else col[0]*i+col[1]*j)
                       for i, j in words(2)):
                    yield v, w, row, col


def controls():
    f = lambda s, y, a, b: (*base(s, y, a, b), s*b)
    good, bad = outputs(f)
    assert (len(good), len(bad)) == (34, 23)
    assert not good & bad and meets_every_direction(good, bad)
    assert list(flat_graphs(f)) == [(True, False, (0, 0), (1, 0))]
    # Extra measurements can remove every flat while preserving separation.
    outside = lambda s, y, a, b: (s*s, y*y, a*a, b*b)
    good, bad = outputs(outside)
    assert not good & bad and len(good) == 9
    assert not list(flat_graphs(outside))
    mark = lambda s, y, a, b: (y*y-s*s, b*b-a*a)
    good, bad = outputs(mark)
    assert not good & bad and len(good) == 4
    assert len(list(flat_graphs(mark))) == 4


def census():
    counts = Counter()
    for c in words(7):
        if next((x for x in c if x), 0) != 1:
            continue
        f = family(c)
        good, bad = outputs(f)
        if good & bad:
            counts["mixed"] += 1
            continue
        assert list(flat_graphs(f)) == [(True, False, (0, 0), (1, 0))]
        counts[len(good), len(bad), meets_every_direction(good, bad)] += 1
    assert counts.pop("mixed") == 1039
    assert sum(counts.values()) == 54
    assert sum(n for (_, _, full), n in counts.items() if full) == 26
    print("54 separators, 26 with no smaller linear quotient")
    print(counts)


if __name__ == "__main__":
    controls()
    census()
