"""Direct tests of the cardinality threshold and its two exceptions."""

from itertools import product


def answers(word, menu):
    return {f for f in menu if (f & word).bit_count() == 1}


def universal(m, menu):
    return all(answers(word, menu) for word in range(1, 1 << m))


def two():
    # Order and duplicates do not affect the set of possible signs.
    # Label 1 is permanent, and 2 can be enabled on any nonblank input.
    n = 4
    vertices = range(1 << n)

    def edges(x):
        return (x & 3).bit_count() * (x >> 2).bit_count()

    far = {x for x in vertices if 8*edges(x) > 3*n}
    covers = min(n - x.bit_count() for x in vertices if x not in far)
    assert covers == 2
    checks = boundary = 0
    for use in product((False, True), repeat=3):
        menu = [k+1 for k, keep in enumerate(use) if keep]
        if not universal(2, menu):
            continue
        free = sorted(set(vertices) - far - {0})
        for row in product((1, 3), repeat=len(free)):
            profiles = {0: 1, **{x: 3 for x in far}, **dict(zip(free, row))}
            signs = {x: {bool(k & 1) for k in answers(profiles[x], menu)} for x in vertices}
            if any(True in signs[x] for x in far):
                continue
            assert signs[0] == {True} and all(len(s) == 1 for s in signs.values())
            bases = [x for x in vertices if signs[x] == {True}]
            for x in bases:
                if any(x != y and x & y == x for y in bases):
                    continue
                assert n - x.bit_count() >= covers
                assert all(signs[x | 1 << i] == {False}
                           for i in range(n) if not x >> i & 1)
                boundary += 1
            checks += 1
    assert checks and boundary
    print("two-label systems, maximal inputs", checks, boundary)


def sample():
    # The complete bipartite graph lets us group all words by two counts.
    # Only the degree and edge count enter the sampler.
    menu = (1 | 4, 2, 4)
    assert universal(3, menu)
    assert universal(2, (3, 2)) and universal(2, (1, 2))
    classes = gray = 0
    for a, b in product(range(101), repeat=2):
        crossed = a*b
        far = 8*crossed > 3*200
        any_edge = crossed > 0
        profile = 1 | (2 if any_edge else 0) | (4 if far else 0)
        valid = answers(profile, menu)
        assert ((1 | 4) in valid) == (not far)
        assert (2 in valid) == any_edge
        mixed = len({bool(k & 1) for k in valid}) == 2
        assert mixed == (any_edge and not far)
        # Replacing the permanent label by a varying label keeps both signs.
        pair = int(not far) | (2 if any_edge else 0)
        assert {k & 1 for k in answers(pair, (1, 2))} == {k & 1 for k in valid}
        # In the fallback construction a sample hit allows exact rescanning.
        other = 1 | (2 if far else 0)
        assert answers(other, (3, 2)) == ({2} if far else {3})
        bad = (10000-crossed)**150 if far else 0
        assert 3*bad <= 10000**150
        classes += 1
        gray += int(mixed)
    assert gray > 0
    print("word classes, mixed classes", classes, gray)


def light():
    # A skewed exposure vector on ten zero sites, in units of 1/100.
    q = (0, 0, 1, 2, 4, 5, 6, 15, 25, 50)
    tested = 0
    for r in range(1, 11):
        sites = [p for p in q if 3*r*p < 100]
        assert 100*(len(q)-len(sites)) <= 3*r*sum(q)
        for mask in range(1, 1 << len(sites)):
            if mask.bit_count() <= r:
                assert 3*sum(p for i, p in enumerate(sites) if mask >> i & 1) < 100
                tested += 1
    print("light extensions", tested)


if __name__ == "__main__":
    two()
    sample()
    light()
