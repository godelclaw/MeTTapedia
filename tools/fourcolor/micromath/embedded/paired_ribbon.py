"""Two triangle sums on separate colourings of the same punctured sphere."""

from itertools import combinations

from double_return import BORDER, CENTRES, component, fill, proper, switch
from port_surface import sphere
from readback import require


# A 22-vertex triangulation found using Brinkmann and McKay's plantri.
LINKS = (
    (0, 1), (0, 5), (0, 6), (1, 2), (1, 6), (1, 7), (1, 8), (2, 3), (2, 8),
    (2, 9), (2, 10), (3, 4), (3, 10), (4, 5), (4, 10), (4, 16), (5, 6), (5, 11),
    (5, 16), (5, 17), (5, 18), (6, 7), (6, 11), (7, 8), (7, 11), (7, 12), (7, 13),
    (8, 9), (8, 13), (8, 14), (8, 15), (9, 10), (9, 15), (9, 16), (10, 16),
    (11, 12), (11, 18), (12, 13), (12, 18), (12, 19), (13, 14), (13, 19),
    (14, 15), (14, 17), (14, 19), (15, 16), (15, 17), (16, 17), (17, 18),
    (17, 19), (18, 19),
)
EDGES = {*LINKS, CENTRES, *((i, v) for v, arc in zip(CENTRES, BORDER) for i in arc)}
TRIANGLES = [t for t in combinations(range(20), 3) if set(combinations(t, 2)) <= set(LINKS)]
FIRST = ((1, 2, 8), (4, 5, 16), (8, 9, 15), (9, 15, 16))
SECOND = ((0, 1, 6), (0, 5, 6), (2, 3, 10), (3, 4, 10))


def mask(t):
    return sum(1 << i for i in t)


def usable(p):
    return {t for t in TRIANGLES if all(p[i] != 3 for i in t)}


def boundary(triangles):
    """Eliminate all columns off the rim, retaining every possible rim sum."""
    basis, sums = {}, {0}
    for t in sorted(triangles):
        row = mask(t)
        while row >= 64:
            lead = row.bit_length()
            if lead not in basis:
                basis[lead] = row
                break
            row ^= basis[lead]
        else:
            sums |= {s ^ row for s in sums}
    return sums


def open_pair(first, second):
    fields = []
    for text, rim in zip((first, second), ("012012", "012021"), strict=True):
        require(len(text) == 20 and text[:6] == rim and set(text) == set("0123"), "start")
        p = dict(enumerate(map(int, text)))
        proper(LINKS, p)
        require(not fill(p), "two distinct centre colours needed")
        fields.append(p)
    return fields


def agree(p, q, rows, other, sites):
    for field, picks in ((p, rows), (q, other)):
        require(set(picks) <= usable(field), "tricoloured triangles")
        odd = set()
        for t in picks:
            odd.symmetric_difference_update(t)
        require(odd == sites and sites and sites <= set(range(6)), "exact rim sum")
    require(boundary(usable(p) & usable(q)) == {0}, "common triangles suffice")


def stuck_once(p):
    # Every switch changing the word has a component through a rim site.
    for i in range(6):
        for d in (1, 2, 3):
            part = component(LINKS, p, d, i)
            require(not fill(switch(p, d, part)), "unexpected one-switch finish")


def restore(p, size):
    part = component(LINKS, p, 1, 2)
    require(len(part) == size, "component size")
    q = switch(p, 1, part)
    require((2, 3) in fill(q), "distinct centre colours")
    q.update(zip(CENTRES, (2, 3), strict=True))
    proper(EDGES, q)
    return "".join(str(q[i]) for i in range(22))


def clear(p, d, x, y):
    stuck_once(p)
    part = component(LINKS, p, d, x)
    require(part == {x, y} and p[x] == 3, "one hidden component")
    q = switch(p, d, part)
    proper(LINKS, q)
    return q


def main():
    sphere(22, sorted(EDGES))
    p, q = open_pair("01201232013101320132", "01202120301321013203")
    require(usable(p) != usable(q), "different triangle choices")
    agree(p, q, FIRST, SECOND, {1, 2, 4, 5})
    a, b = boundary(usable(p)), boundary(usable(q))
    require(a == {0, 54, 36, 18} and b == {0, 54, 34, 20}, "rim sums")
    require(all(v & ~mask(arc) for v in (a | b) - {0} for arc in BORDER),
            "a sum supported on just one arc")
    print("Different triangles", sorted(a & b), restore(p, 2), restore(q, 2))

    # The conclusion is a disjunction. This second field cannot finish directly.
    p, q = open_pair("01201232013101320132", "01202132013013120320")
    stuck_once(q)
    require(boundary(usable(p)) & boundary(usable(q)) == {0, 54}, "intersection")
    print("Only the first side can finish in one switch", restore(p, 2))

    p, q = open_pair("01201232313101020132", "01202130301212013203")
    require(boundary(usable(p)) == {0} and boundary(usable(q)) == {0, 20}, "initial sums")
    p, q = clear(p, 3, 8, 14), clear(q, 1, 6, 11)
    agree(p, q, FIRST, SECOND, {1, 2, 4, 5})
    stuck_once(q)
    print("After preparation", sorted(boundary(usable(p)) & boundary(usable(q))),
          restore(p, 2))


if __name__ == "__main__":
    main()
