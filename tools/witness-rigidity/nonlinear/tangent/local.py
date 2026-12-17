"""Direct ternary counts for the midpoint capacity bound."""

from collections import Counter, defaultdict
from itertools import product

F = range(3)


def words(n):
    return tuple(product(F, repeat=n))


def add(x, y, sign=1):
    return tuple((a+sign*b) % 3 for a, b in zip(x, y, strict=True))


def neg(x):
    return tuple(-a % 3 for a in x)


def audit(labels, centers, q, m, k):
    """Check all valid centers with two full rows. Allow all lifts."""
    ys = words(m)
    zs = words(k)
    steps = list(product(ys, zs))
    hist = Counter()
    for x, b, u, size in centers:
        true = [v for v in zs if not any(q(x, b, v))]
        assert true
        ranks = []
        for v in zs:
            image = {add(q(x, add(b, t), add(v, e)),
                         q(x, add(b, t, -1), add(v, e, -1)), -1)
                     for t, e in steps}
            r = next(i for i in range(m+k+1) if 3**i == len(image))
            hist[r] += 1
            ranks.append(r)
            # All matching offsets per midpoint, allowing multiple lifts.
            pairs = defaultdict(list)
            for t, e in steps:
                if not any(q(add(x, u), add(b, t), add(v, e)) +
                           q(add(x, u, -1), add(b, t, -1), add(v, e, -1))):
                    pairs[t].append(e)
            assert len(pairs) <= 3**(m+k-r)
            if v in true:
                assert 2*len(pairs) <= 3**(m+k-r) + size
                # Check every permitted reflection before selecting lifts.
                graph = {t+e for t in pairs for e in pairs[t]}
                for a in graph:
                    seen = set()
                    for i in graph:
                        if neg(add(a, i)) in graph:
                            seen.add(add(i[:m], a[:m], -1))
                    assert len(seen) <= size
        if size*3**k < 3**m:
            assert min(ranks) < 2*k
        # The two endpoint lists must really cover all second inputs.
        for side in (1, -1):
            for t in ys:
                assert any(not any(q(add(x, u, side), t, z)) for z in zs)
    print(labels, "derivative ranks", dict(sorted(hist.items())))


def full():
    # Componentwise products with extra witness choices at a zero site.
    def q(x, y, z):
        return tuple((b-a*c) % 3 for a, b, c in zip(x, y, z, strict=True))

    def centers():
        for x, y in product(words(2), repeat=2):
            if all(a or not b for a, b in zip(x, y)):
                yield x, y, tuple(int(not i) for i in x), 3**sum(bool(i) for i in x)

    audit("two-site exact test", centers(), q, 2, 2)


def sparse():
    # A three-row test with a zero joint derivative.
    def q(x, y, z):
        return ((y[0]**2+y[1]**2-x[0]*z[0]) % 3,)

    assert all(any(not any(q((0,), y, z)) for z in words(1)) == (y == (0, 0))
               for y in words(2))
    audit("singular", [((0,), (0, 0), (1,), 1)], q, 2, 1)


def threshold():
    # The boundary can be tight with rank 2k at every midpoint.
    def q(x, y, z):
        return (((1+x[0])*(y[0]+y[1]-z[0])) % 3,
                ((1-x[0])*(y[0]-y[1]-z[0])) % 3)

    assert all(any(not any(q((0,), y, z)) for z in words(1)) == (y[1] == 0)
               for y in words(2))
    audit("boundary", [((0,), (a, 0), (1,), 3) for a in F], q, 2, 1)


def sets():
    # Compare every subset in dimensions through two and every anchor.
    data = Counter()
    for d in range(3):
        points = words(d)
        for mask in range(1, 1 << len(points)):
            A = {x for i, x in enumerate(points) if mask & (1 << i)}
            for a in A:
                hits = {b for b in A if neg(add(a, b)) in A}
                assert 2*len(A) <= 3**d + len(hits)
                data[d, 2*len(A) == 3**d + len(hits)] += 1
    print("reflection, by dimension and equality", dict(data))


if __name__ == "__main__":
    sets()
    full()
    sparse()
    threshold()
