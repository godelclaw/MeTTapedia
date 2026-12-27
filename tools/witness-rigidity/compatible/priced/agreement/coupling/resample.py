"""Direct conditional counts on two public and two hidden labels per side."""

from itertools import product


def events():
    return list(product((0, 1), repeat=4))


def flat(a):
    return sum(a[:2]) == sum(a[2:])


def centered(a):
    return flat(a) and not sum(a)


def conditional(a, b, swap, mask=None):
    total = 0
    for x in range(4):
        i, h = divmod(x, 2)
        j = i ^ swap
        bits = (0, 1) if mask is None else (h ^ mask[2 * i + j],)
        for k in bits:
            total += a[x] * b[2 * j + k]
    return total


def all_public():
    total = mixed = works = proper = 0
    for u, x, v in product(events(), repeat=3):
        a = [i * (2 * j - 1) for i, j in zip(u, x)]
        exact = all(not conditional(a, v, swap) for swap in (0, 1))
        predicted = (not sum(a) or not sum(v)) and (flat(a) or flat(v))
        assert exact == predicted
        total += 1
        works += exact
        mixed += exact and not centered(a) and any(v)
        if v[0] == v[1] and v[2] == v[3] and v[0] != v[2]:
            for mask in events():
                assert all(not conditional(a, v, s, mask) for s in (0, 1)) == centered(
                    a
                )
                proper += 1
    print(
        total,
        "product tests,",
        works,
        "robust,",
        mixed,
        "using a flat opposite frequency,",
        proper,
        "tests with a readable proper event",
    )
    assert mixed


def witness():
    # The only public plan agreeing on the neutral label matches equal labels.
    # Lift it with any of the sixteen cellwise hidden-bit permutations.
    u = (1, 1, 0, 0)
    a = (-1, 1, 0, 0)
    for mask in events():
        assert conditional(u, u, 0, mask) == 2
        assert conditional(a, u, 0, mask) == conditional(u, a, 0, mask) == 0
        # The transpose uses the same permutation on each diagonal cell.
    # A hidden opposite event biased by a correlated lift.
    v = (1, 0, 0, 0)
    assert conditional(a, v, 0) == 0
    assert conditional(a, v, 0, (0, 0, 0, 0)) == -1
    print("half-mass conditioning and the hidden-event counterexample passed")


if __name__ == "__main__":
    all_public()
    witness()
