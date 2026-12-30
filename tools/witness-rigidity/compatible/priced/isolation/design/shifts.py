"""Direct intersections of translates with all test sets in small fields."""
from itertools import permutations, product


def translates(p, c):
    return [sum(1 << ((x + y) % p) for y in c) for x in range(p)]


def check(p, c, d):
    masks = translates(p, c)
    m = len(c)
    assert m*d >= 2*p
    for a in range(1 << p):
        n = a.bit_count()
        sizes = [(a & t).bit_count() for t in masks]
        assert sum((p*z - n*m)**2 for z in sizes) <= p**3*n
        assert n*sum(d*z < n for z in sizes) <= d*d*p
    return 1 << p


def patterns(p):
    squares = {x*x % p for x in range(1, p)}
    return {tuple((y-x) % p in squares for x, y in ((0, i), (0, j), (i, j)))
            for i, j in permutations(range(1, p), 2)}


def main():
    total = classes = 0
    for p in (3, 5, 7, 11, 13):
        for e in range(1, p):
            if (p-1) % e:
                continue
            seen = set()
            for u in range(1, p):
                if u in seen:
                    continue
                c = {u*pow(i, e, p) % p for i in range(1, p)}
                seen.update(c)
                total += check(p, c, (2*p+len(c)-1)//len(c))
                classes += 1
    assert (True,)*3 not in patterns(5)
    assert patterns(13) == set(product((True, False), repeat=3))
    p = 53
    c = set(range(1, 27))
    n = len(c)
    ts = translates(p, c)
    err = sum((p*(ts[0] & t).bit_count()-n*n)**2 for t in ts)
    assert err > p**3*n
    print(classes, total, len(patterns(5)), len(patterns(13)), err, p**3*n)


if __name__ == "__main__":
    main()
