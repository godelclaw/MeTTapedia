"""Two orbits at eight values, and a nonassociative example at nine."""

from itertools import product

V = list(product(range(3), repeat=3))
ZERO = V[0]
BASIS = (V[9], V[3], V[1])
PAIRS = [(i, j) for i in range(3) for j in range(i, 3)]


def add(u, v):
    return tuple((a + b) % 3 for a, b in zip(u, v))


def apply(rows, v):
    return tuple(sum(a*b for a, b in zip(row, v)) % 3 for row in rows)


def field(x, y):
    return tuple(a*b % 3 for a, b in zip(x, y))


def dual(x, y):
    return x[0]*y[0] % 3, x[1]*y[1] % 3, (x[1]*y[2] + x[2]*y[1]) % 3


def nine(u, v):
    x, y, z = u
    a, b, c = v
    return ((x*c + z*a - x*b - y*a) % 3,
            (y*c + z*b - x*b - y*a) % 3, z*c % 3)


def commuting(m):
    return all(m(x, m(y, z)) == m(y, m(x, z))
               for x, y, z in product(BASIS, repeat=3))


def colors(m):
    return {add(x, m(x, x)) for x in V}


def orbits():
    first = set()
    second = set()
    count = 0
    for rows in product(V, repeat=3):
        lookup = {apply(rows, x): x for x in V}
        if len(lookup) != len(V):
            continue
        count += 1
        e = [apply(rows, x) for x in BASIS]
        for op, seen in [(field, first), (dual, second)]:
            seen.add(tuple(lookup[op(e[i], e[j])] for i, j in PAIRS))
    assert count == 11232 and not first.intersection(second)
    assert (len(first), len(second)) == (1872, 5616)
    return count, len(first), len(second)


if __name__ == "__main__":
    for m in (field, dual, nine):
        assert all(m(x, y) == m(y, x) for x, y in product(V, repeat=2))
        expected = (8, True) if m != nine else (9, False)
        assert (len(colors(m)), commuting(m)) == expected
        print(m.__name__, len(colors(m)), commuting(m))
    print("basis changes and orbit sizes", *orbits())
