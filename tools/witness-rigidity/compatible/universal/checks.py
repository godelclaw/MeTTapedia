"""Independent finite checks for the measurement and sample bounds."""

from collections import Counter
from itertools import combinations_with_replacement, product


def rank(rows):
    basis = {}
    for row in rows:
        v = list(row)
        for i in range(len(v)):
            t = v[i]
            if t % 3 == 0:
                continue
            if i not in basis:
                basis[i] = [(u * t) % 3 for u in v]
                break
            v = [(u - t*w) % 3 for u, w in zip(v, basis[i])]
    return len(basis)


def add(x, v, s=1):
    return tuple((a + s*b) % 3 for a, b in zip(x, v))


def lift(x):
    return (1,) + x + tuple(a*b % 3 for a, b in combinations_with_replacement(x, 2))


def unit(n, i):
    return tuple(int(k == i) for k in range(n))


def one_letter():
    words = list(product(range(3), repeat=2))
    signs = [z for z in words if z[0]]
    masks = set()
    for c in product(range(3), repeat=6):
        def q(x):
            return sum(a*b for a, b in zip(c, lift(x))) % 3

        if all(a == 0 for a in c[1:]):
            continue
        detected = []
        for h in (1, 2):
            def reading(z):
                return tuple((1+h*z[0])*u % 3 for u in z) + (q(z),)

            good = {reading(z) for z in words if z[0] or not z[1]}
            bad = {reading(z) for z in words if not z[0] and z[1]}
            assert good.isdisjoint(bad)
            detected.append(any(all(reading(add(x, w)) != reading(add(x, w, -1))
                                    for w in (x, (0, 1))) for x in signs))
        assert any(detected)
        masks.add(sum(1 << i for i, x in enumerate(words) if q(x) == 0))

    values, derivatives = Counter(), Counter()
    for m in range(1 << len(words)):
        sample = [x for i, x in enumerate(words) if m >> i & 1]
        reveals = not any(z & m == m for z in masks)
        assert reveals == (rank(lift(x) for x in sample) == 6)
        if reveals:
            values[len(sample)] += 1
        if rank((1, *x) for x in sample) == 3:
            derivatives[len(sample)] += 1
    print("One site, qualifying subsets by size", dict(values), dict(derivatives))


def centres(m):
    result = {(t, y)*m for t in (1, 2) for y in range(3)}
    for z in ((1, 0), (1, 1), (2, 0)):
        x = z*m
        for i in range(m):
            for d in (1, 2):
                result.add(add(x, unit(2*m, 2*i+1), d))
            result.add(add(x, unit(2*m, 2*i), z[0]))
    return sorted(result)


def compare_rows(m):
    """Check all scalar quadratic additions to each product via row spans."""
    stars = centres(m)
    signs = [
        tuple(u for pair in z for u in pair)
        for z in product(list(product((1, 2), range(3))), repeat=m)]
    assert set(stars) <= set(signs) and len(stars) <= 9*m+6

    def rows(points, kind, h):
        # Site zero suffices by permutation symmetry of both samples.
        for x in points:
            t, y = x[:2]
            radial = ((y-h*t) % 3 != 0 if kind == "arc" else h*t % 3 == 1)
            w = ((t, y) if radial else (0, 1)) + (0,)*(2*m-2)
            yield add(lift(add(x, w)), lift(add(x, w, -1)), -1)

    for kind, choices in (("arc", range(3)), ("fan", (1, 2))):
        for h in choices:
            assert rank(rows(stars, kind, h)) == rank(rows(signs, kind, h))
    print("Sites, distinct test centres, all sign centres", m, len(stars), len(signs))


def deleted(m):
    x = (1, 0)*m
    frame = [x] + [add(x, unit(2*m, i)) for i in range(2*m)]
    stars = centres(m)
    assert len(set(frame)) == 2*m+1
    for j in range(len(frame)):
        def affine(z):
            v = add(z, x, -1)
            return (1-sum(v)) % 3 if j == 0 else v[j-1]

        def extra(z):
            return affine(z)**2 % 3

        def differs(z, w):
            return extra(add(z, w)) != extra(add(z, w, -1))

        assert all(affine(z) == int(k == j) for k, z in enumerate(frame))
        for k, z in enumerate(frame):
            if k != j:
                assert not extra(z) and not any(differs(z, unit(2*m, i)) for i in range(2*m))
        assert any(differs(z, (0,)*(2*i) + (z[2*i:2*i+2] if z[2*i+1] else (0, 1))
                           + (0,)*(2*m-2*i-2)) for z in stars for i in range(m))
    print("Sites, hidden squares, flag test centres", m, len(frame), len(stars))


if __name__ == "__main__":
    one_letter()
    for sites in range(1, 5):
        compare_rows(sites)
    deleted(12)
