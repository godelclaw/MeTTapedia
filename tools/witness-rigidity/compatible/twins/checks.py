"""Cross-check the paired readings by counting active labels directly."""

from functools import cache
from itertools import product

T = range(3)
TRIPLES = list(product(T, repeat=3))


def add(a, b, sign=1):
    return tuple((x + sign*y) % 3 for x, y in zip(a, b))


@cache
def fits(m, n, u, v):
    c, d, e = u
    f, g, h = v
    for p, q, r, s in product(T, repeat=4):
        for x, y in product(T, repeat=2):
            odd = set()
            for sign in (-1, 1):
                for a, b in (
                    (sign*(m + x*(x*c + y*e)) + x*p + y*q, n + sign*(x*f + y*h)),
                    (sign*(m + y*(x*e + y*d)) + x*r + y*s, n + sign*(x*h + y*g)),
                ):
                    if b % 3 and a % 3:
                        odd.symmetric_difference_update({a % 3})
            if odd:
                break
        else:
            return True
    return False


def agrees(a, b, w):
    if a[0] == a[1] and b[0] == b[1]:
        return w[0] == w[1]
    if a[0] == b[0] == 0:
        return w[0] == 0
    return w[1] == 0


def main():
    passes = 0
    counts = [0]*4
    for a, b in product(TRIPLES, repeat=2):
        u, v = add(a, b), add(a, b, -1)
        checks = [fits(1, 0, a, a), fits(0, 0, b, a),
                  fits(1, 1, u, u), fits(1, 1, a, u)]
        passes += all(checks)
        if checks.count(False) > 1:
            continue
        for w in TRIPLES:
            if agrees(a, b, w):
                continue
            if (fits(0, 1, w, b) or
                    all(fits(1, 0, t, w) for t in (a, u, v))):
                assert not all(checks), (a, b, w)
                counts[checks.index(False)] += 1
    print("Passing anchor pairs", passes, "out of", len(TRIPLES)**2)
    print("Violations when one comparison is omitted", counts)
    assert passes == 10 and all(counts)


if __name__ == "__main__":
    main()
