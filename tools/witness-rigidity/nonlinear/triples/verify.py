"""Direct finite checks of the triangle argument and its two extreme cases."""
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "correction"))
from local import F, BITS, mark, project, uniform


def linear(u, v, w, a, b, c):
    return not any((a*i+b*j+c*k) % 3 for i, j, k in zip(u, v, w, strict=True))


def triangle(u, v, w):
    for a, b, c, t in product(F, repeat=4):
        if linear(u, v, w, t-a-b, t-a-c, t-b-c):
            yield a, b, c, t


def check_slopes():
    basis = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    assert list(triangle(*basis)) == [(a, a, a, -a % 3) for a in F]
    cases = 0
    for u in product(F, repeat=3):
        pairs = [(v, w) for v, w in combinations(basis, 2)
                 if all(not (b or c) or not linear(u, v, w, a, b, c)
                        for a, b, c in product(F, repeat=3))]
        assert pairs
        for v, w in pairs:
            for a, b, c, t in triangle(u, v, w):
                if not c:
                    assert a == b == t
                    cases += 1
        for v in product(F, repeat=3):
            outsiders = [w for w in basis if all(not linear(u, v, w, a, b, 1)
                                                 for a, b in product(F, repeat=2))]
            assert outsiders
            for w in outsiders:
                assert all(not t for a, b, c, t in triangle(u, v, w) if b == c == 0)
    print("compatible shifts for two chosen anchors", cases)


def accept(x, y, w, h):
    # An exact system with independent slopes and a nonzero pivot shift.
    return (h*h == h and
            all((k-i*i) % 3 == j*(1-k) % 3 == (h-1)*k % 3 == 0
                for i, j, k in zip(x, y, w, strict=True)))


def exact():
    words = tuple(product(F, repeat=3))
    zeros = 0
    for x, y in product(words, repeat=2):
        actual = {(w, h) for w, h in product(words, F) if accept(x, y, w, h)}
        want = set()
        if all(i or not j for i, j in zip(x, y, strict=True)):
            w = tuple(int(i != 0) for i in x)
            size = sum(w)
            want.add((w, 1))
            if size == 0:
                want.add((w, 0))
            else:
                shifts = [c for c in F if (w, (size+c) % 3) in actual]
                assert shifts == [(1-size) % 3]
        assert actual == want
        zeros += len(actual)
    assert zeros == 7**3+1
    print("three-site exact system, lifted roots", zeros)


def cross():
    # A mark is the only dependence on a single letter. Check its full range.
    marks = {mark(x, y) for x in (1, 2) for y in BITS}
    assert marks == set(BITS)
    # Both h=0 and h=1 are legal on blank blocks. h=2 fails the bit test.
    tags = {v: {h for h in F if h*h == h and uniform(project(v)+(0,), v, h)}
            for v in product(BITS, repeat=6)}
    assert tags[(0,)*6] == {0, 1}
    for n in range(1, 8):
        bad = 0
        for sites in combinations(range(6*n), 3):
            crossed = any(i//6 == j//6 and i//3 != j//3
                          for i, j in combinations(sites, 2))
            blocks = {i//6 for i in sites}
            for letters in product(BITS, repeat=3):
                allowed = {0, 1}
                data = dict(zip(sites, letters, strict=True))
                for b in blocks:
                    word = tuple(data.get(6*b+i, 0) for i in range(6))
                    allowed &= tags[word]
                assert (not allowed) == (crossed and all(letters))
                bad += int(not allowed)
        assert bad == 54*n*(n-1)+18*n
        print("blocks", n, "exceptional site triples", bad)
    for n in range(1, 501):
        blocks = 2112*n
        s = 1056*n-2-18
        assert 2*s*s <= 27*(54*blocks*(blocks-1)+18*blocks)


if __name__ == "__main__":
    check_slopes()
    exact()
    cross()
