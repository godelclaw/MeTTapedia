"""Finite label calculations and the effect of allowing larger derivatives."""

from itertools import product

T = range(3)
LABELS = list(product(T, repeat=2))


def add(a, b, t=1):
    return tuple((x + t*y) % 3 for x, y in zip(a, b))


def three():
    count = 0
    for b, p, q in product(T, LABELS, LABELS):
        odd = set()
        for v in [add(p, (1, b)), add(q, (1, 0)), add(q, (1, 0), -1)]:
            if v != (0, 0):
                odd.symmetric_difference_update([v])
        if not odd:
            count += 1
            assert p[0] != 2 and (p[1]+b) % 3 == 0 and q[0] != 0 and q[1] == 0
    assert count == 6
    print(count, "of", 3**5, "comparisons have even counts")


def sources():
    # The two observed slopes on the flat axis must be opposite.
    # Ask for V twice and U once, after normalizing the zero of the
    # vertical reading to y = 0. Ignore the activation requirements and allow
    # arbitrary nonzero labels with the indicated coordinates.
    counts = [0, 0, 0]
    for a, b in product(LABELS, repeat=2):
        available = [{add(a, (y, 0)), add(b, (-y, 0))} for y in T]
        for u, v in product(LABELS, repeat=2):
            if not u[0] or u[1] or not v[1]:
                continue
            if v in available[1]:
                counts[0] += 1
                if v in available[2]:
                    counts[1] += 1
                    if u in available[0]:
                        counts[2] += 1
    assert counts[0] and counts[1] and not counts[2]
    print("Survivors after one, two and three labels", counts)


POINTS = list(product(T, repeat=4))


def rank(rows):
    basis = {}
    for row in rows:
        a = list(row)
        for i in range(len(a)):
            t = a[i] % 3
            if t:
                if i not in basis:
                    basis[i] = [t*x % 3 for x in a]
                    break
                a = [x - t*y for x, y in zip(a, basis[i])]
    return len(basis)


def boundary(e):
    good, bad, ranks, short = set(), set(), set(), set()
    for t, y, s, z in POINTS:
        out = ((y*y - t*t) % 3, (s*s + s) % 3, ((1+s)*z) % 3, e*y*z % 3)
        if (t or not y) and (s or not z):
            good.add(out)
            if not t and not y:
                short.add(out)
        else:
            bad.add(out)
        if t and s:
            rows = [(-2*t, 2*y, 0, 0), (0, 0, 2*s+1, 0),
                    (0, 0, z, 1+s), (0, e*z, 0, e*y)]
            ranks.add(rank(rows))
    return len(good), len(short), len(good & bad), sorted(ranks)


if __name__ == "__main__":
    three()
    sources()
    sample = [boundary(e) for e in T]
    assert sample == [(8, 4, 0, [2]), (14, 4, 0, [2, 3]), (14, 4, 0, [2, 3])]
    print("Full count, restricted count, overlap and ranks", sample)
