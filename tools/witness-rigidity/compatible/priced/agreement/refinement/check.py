"""Exact controls for resampling with fixed uniform marginals."""

from itertools import permutations, product


def refines(a, b):
    return len(set(a)) == len(set(zip(a, b)))


def parts(n):
    if n == 0:
        yield ()
    else:
        for a in parts(n - 1):
            for i in range(max(a, default=-1) + 2):
                yield a + (i,)


def vertices(n):
    return [tuple(n * i + j for i, j in enumerate(s)) for s in permutations(range(n))]


def scores(f, verts):
    return tuple(sum(f[t] for t in s) for s in verts)


def keeps(a, b):
    # The only new vertices of the sliced polytope lie on edges crossing zero.
    return all(y <= 0 for x, y in zip(a, b) if x <= 0) and all(
        u * y <= x * v for x, y in zip(a, b) if x < 0 for u, v in zip(a, b) if u > 0
    )


def profiles(f, n):
    return tuple(
        tuple(f[n * i + j] - f[n * i] for j in range(1, n)) for i in range(n)
    ), tuple(tuple(f[n * i + j] - f[j] for i in range(1, n)) for j in range(n))


def census():
    n = 3
    vs = vertices(n)
    boxes = {}
    for a, b in product(parts(n), repeat=2):
        tags = list(product(a, b))
        boxes[a, b] = [tuple(i for i, t in enumerate(tags) if t == tag) for tag in tags]
    total = mixed = passes = exceptions = cuts = 0
    for f in product((-1, 0, 1), repeat=n * n):
        xs = scores(f, vs)
        left, right = profiles(f, n)
        for (a, b), cells in boxes.items():
            g = [sum(f[j] for j in c) * (36 // len(c)) for c in cells]
            ys = scores(g, vs)
            same = all(x * 36 == y for x, y in zip(xs, ys))
            assert same == (refines(a, left) and refines(b, right))
            ok = keeps(xs, ys)
            total += 1
            if min(ys) < 0 < max(ys):
                assert ok == same
                mixed += 1
                passes += ok
            elif ok and not same:
                exceptions += 1
            if not ok and all(y <= 0 for x, y in zip(xs, ys) if x <= 0):
                cuts += 1
    print(
        total,
        "cases,",
        mixed,
        "mixed,",
        passes,
        "of those pass,",
        exceptions,
        "one-sided exceptions,",
        cuts,
        "need mixtures",
    )
    assert min(passes, exceptions, cuts) > 0


def design():
    ps = list(parts(4))
    total = works = 0
    for a in product((-1, 0, 1), repeat=4):
        balanced = [
            u
            for u in ps
            if all(sum(v for i, v in zip(u, a) if i == j) == 0 for j in set(u))
        ]
        for base, profile in product(ps, repeat=2):
            candidates = [
                u for u in balanced if refines(u, base) and refines(u, profile)
            ]
            least = list(zip(base, profile))
            predicted = all(
                sum(v for i, v in zip(least, a) if i == j) == 0 for j in set(least)
            )
            assert predicted == bool(candidates)
            if candidates:
                assert len(set(least)) == min(len(set(u)) for u in candidates)
                works += 1
            total += 1
    print(total, "balance problems,", works, "attainable")


def sharp():
    vs = vertices(4)
    xy = list(product(range(4), repeat=2))
    public = [1 if i // 2 != j // 2 else -1 for i, j in xy]
    hidden = [int(i % 2 != j % 2) for i, j in xy]
    f = [a + b for a, b in zip(public, hidden)]
    # Restore equal hidden bits, uniformly. No interior image.
    x, y = scores(f, vs), scores(public, vs)
    assert min(y) < 0 < max(y) and keeps(x, y) and x != y
    # Restore independent hidden bits. This time a zero can become positive.
    z = scores([2 * a + 1 for a in public], vs)
    assert min(z) < 0 < max(z) and not keeps(x, z)
    # No straddling even with independent restoration.
    x = scores([-i for i in hidden], vs)
    assert keeps(x, (-2,) * len(x)) and min(x) < -2 < max(x)
    print("both missing-hypothesis controls passed")


if __name__ == "__main__":
    census()
    design()
    sharp()
