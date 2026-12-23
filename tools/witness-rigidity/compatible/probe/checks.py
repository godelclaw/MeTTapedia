"""An independent check of the short walks and the sharp example."""

from collections import Counter
from itertools import product


def moves(x):
    for i, t in enumerate(x):
        y = list(x)
        y[i] = -t if i % 2 == 0 else (t+1) % 3
        yield tuple(y)


def ball(x):
    return {x, *moves(x), *(z for y in moves(x) for z in moves(y))}


def observe(x, extra):
    t, y, u, z = x
    values = (t*(1+t), y*(1+t), u*(1+u), z*(1+u), extra*(t+u+t*u))
    return tuple(a % 3 for a in values)


def active(x, i, extra):
    def changes(v):
        a = tuple(s+t for s, t in zip(x, v))
        b = tuple(s-t for s, t in zip(x, v))
        return observe(a, extra) != observe(b, extra)

    radial = tuple(t if j//2 == i else 0 for j, t in enumerate(x))
    return changes(radial) and changes(tuple(int(j == 2*i+1) for j in range(4)))


def check():
    signs = list(product((1, -1), range(3), (1, -1), range(3)))
    for extra in range(3):
        good, bad = set(), set()
        for x in product((0, 1, -1), repeat=4):
            t, y, u, z = x
            (good if (t or not y) and (u or not z) else bad).add(observe(x, extra))
        assert not good & bad
        sets = [{i for i in range(2) if active(x, i, extra)} for x in signs]
        expected = {0, 1} if extra else set()
        assert sum(bool(s) for s in sets) == (9 if extra else 0)
        for x in signs:
            assert len(ball(x)) == 13
            assert {i for y in ball(x) for i in range(2) if active(y, i, extra)} == expected
        print("Extra coefficient, legal count, hits", extra, len(good), Counter(map(len, sets)))
    for m in (1, 2, 4, 8, 12):
        count = len(ball((1, 0)*m))
        assert count == 2*m*m+2*m+1
        print("Sites, two-step centres, all centres", m, count, 6**m)


if __name__ == "__main__":
    check()
