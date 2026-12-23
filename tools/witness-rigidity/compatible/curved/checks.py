"""Two-site checks with a repeated square, including a zero of the vertical quadratic."""

from itertools import product

T = range(3)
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


def values(x, e, k):
    t, y, s, z = x
    return ((t*t + s*s) % 3, (y*y + z*z + e*y*z) % 3,
            (t*y + s*z) % 3, (k*(y+z)) % 3)


def check(e, k):
    good, bad, ranks = set(), set(), set()
    for x in POINTS:
        t, y, s, z = x
        out = values(x, e, k)
        (good if (t or not y) and (s or not z) else bad).add(out)
        if t and s:
            rows = [(2*t, 0, 2*s, 0), (0, 2*y+e*z, 0, 2*z+e*y),
                    (y, t, z, s), (0, k, 0, k)]
            ranks.add(rank(rows))
    return len(good), len(good & bad), sorted(ranks)



def verify(e, k, count, ranks):
    assert check(e, k) == (count, 0, ranks)
    dimension = 3 + k
    live = []
    for t, y, s, z in POINTS:
        good = (t or not y) and (s or not z)
        v = values((t, y, s, z), e, k)[:dimension]
        live.append((bool(good), v))
    differences = {tuple(sign*(x-y) % 3 for x, y in zip(a, b))
                   for u, a in live if u for v, b in live if not v for sign in (-1, 1)}
    assert len(differences) == 3**dimension - 1
    print("Dimension", dimension, "legal outputs", count, "sign ranks", ranks,
          "forbidden nonzero differences", len(differences))


if __name__ == "__main__":
    verify(0, 0, 10, [2, 3])
    verify(1, 1, 20, [2, 3, 4])
    assert check(1, 0)[1] > 0
