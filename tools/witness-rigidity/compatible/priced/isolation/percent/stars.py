"""Exhaustive crossing checks at a skipped center, with exact cost controls."""
from fractions import Fraction
from itertools import product

from crossings import subsets


def crosses():
    vertices = range(4)
    words = subsets(vertices)
    masks = [(x, s) for x in words for s in words]
    arms = frozenset({0, 1})
    count = hits = one = avoided = distort = cylinders = 0

    for left in [arms, arms | {3}]:
        right = set(vertices) - left
        required = {frozenset({i, 2}) for i in arms}
        optional = {frozenset(e) for e in product(left, right)} - required
        for extra in subsets(optional):
            g = required | extra
            neighbors = {i: set().union(*(p - {i} for p in g if i in p)) for i in vertices}
            legal = [x for x in words if all(not e <= x for e in g)]

            def sound(x, a, y, b):
                if (x ^ y) & a & b:
                    return False
                return all(z in legal for z in words if not (x ^ z) & a and not (y ^ z) & b)

            # The anchor skips 2, reads 0 only on the left and 1 only on the right.
            for x in legal:
                if x & (neighbors[0] | neighbors[1]):
                    continue
                for a, b in product([{0}, {0, 3}], [{1}, {1, 3}]):
                    if not sound(x, a, x, b):
                        continue
                    for y in legal:
                        for c, d in product(words, repeat=2):
                            if not sound(y, c, y, d):
                                continue
                            first = sound(x, a, y, d)
                            second = sound(y, c, x, b)
                            if arms <= y and first != second and 2 not in c & d:
                                avoided += 1
                            if not first or not second:
                                continue
                            count += 1
                            if len(y & arms) == 1 and 2 not in c & d:
                                one += 1
                            if arms <= y:
                                hits += 1
                                assert 2 in (c & d) - y
                                assert 2 in right and len(neighbors[2] & y) >= 2
                                for i in neighbors[2] & y:
                                    assert (neighbors[2] - {i}) & y

            weights = {x: 179 ** (4 - len(x)) for x in legal}
            for x, outside in masks:
                if x not in legal:
                    continue
                free = {i for i in left - outside if not neighbors[i] & x}
                fiber = {y: weights[y] for y in legal if x ^ y <= free}
                for s in words:
                    cylinders += 1
                    mass = sum(w for y, w in fiber.items() if not (x ^ y) & s)
                    bill = 180 ** len(s & free & x) * Fraction(180, 179) ** len((s & free) - x)
                    assert bill * mass == sum(fiber.values())
                    distort += bool(s & left - outside - free)
    print(count, hits, one, avoided, cylinders, distort)
    assert min(hits, one, avoided, distort) > 0


def constants():
    # log(u^k) <= k(u-1).
    a, b = Fraction(25241, 25000), Fraction(43, 40)
    assert a**30 >= Fraction(4, 3) and b**72 >= 180
    assert 129600 * 30 * (a - 1) <= 37500
    assert 259200 * 72 * (b - 1) <= 1400000
    assert Fraction(259200, 179) <= 1500
    assert 3 * 129600 == 388800


if __name__ == "__main__":
    constants()
    crosses()
