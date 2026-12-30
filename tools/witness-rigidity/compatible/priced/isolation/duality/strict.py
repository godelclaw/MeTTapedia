"""Check orientation, choice of origin and strict signs with rational arithmetic."""

from fractions import Fraction
from itertools import permutations
from math import floor

from complete import first, skeleton


def orient(l, x, y, h, u, w):
    c, p, length, t, paths = skeleton(l, x, y, h, u, w)
    flip = t < Fraction(1, 2)
    if flip:
        p = {e: p[e]-c[e] for e in p}
        c = {e: -c[e] for e in c}
        t = 1-t
    assert 2*t-1 >= Fraction(1, length)
    f = {0: Fraction(0)}
    for path in paths:
        for i, j in zip(path, path[1:]):
            value = f[i]+p[i, j]-t*c[i, j]-Fraction(1, length)
            assert f.setdefault(j, value) == value
    light = [e for e in c if abs(c[e]) != h]
    assert len(light) <= 1

    def change(origin):
        d = {i: floor(v-origin) for i, v in f.items()}
        return {e: p[e]-d[e[1]]+d[e[0]] for e in p}

    initial = change(0)
    failed = any(c[e]*initial[e] <= 0 for e in c)
    if light:
        i, j = light[0]
        origin = f[i] if c[i, j] > 0 else f[j]
    else:
        origin = 0
    q = change(origin)
    assert all(0 < c[e]*q[e] and abs(q[e]) <= h for e in c)
    return c, q, length, t, {i: (v-origin) % 1 for i, v in f.items()}, flip, failed


def strict(l, x, y, h, u, w, search=False):
    c, p, length, t, f, flip, failed = orient(l, x, y, h, u, w)
    n = len(f)
    for i, j in permutations(range(n), 2):
        a = c.setdefault((i, j), -1)
        b = p.setdefault((i, j), -2)
        assert 0 < a*b and abs(a) <= h and abs(b) <= h
        assert b <= t*a + Fraction(1, length) + f[j]-f[i]
    if search:
        assert first(n, c, p, length) == length
    return length, flip, failed


def check():
    # A positive unit edge becomes zero at origin 0, and positive again
    # after choosing the origin at its tail.
    length, flip, failed = strict(1, 2, 3, 2, 3, 7, search=True)
    assert length == 33 and not flip and failed
    count = flipped = missed = searched = 0
    for m in range(2, 25):
        for h in range(2, 26):
            s = 1 + (m*h % 2)
            search = m <= 3 and h <= 5
            length, flip, failed = strict(1, m, m, h, m*h-s, m*h+s, search)
            assert length == 2*m*(m+1)*h
            count += 1
            flipped += flip
            missed += failed
            searched += search
    print("even examples, reversals, unshifted sign failures, direct searches",
          count, flipped, missed, searched)


if __name__ == "__main__":
    check()
