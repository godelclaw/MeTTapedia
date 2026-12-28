"""Cross-check convex menu costs and the local test on small full cubes."""

from itertools import permutations, product
from check import best, chain_best, convex, subsets


def chains(n):
    for order in permutations(range(n)):
        path = [0]
        for i in order:
            path.append(path[-1] | 1 << i)
        yield path


def ends(menus):
    E = set(menus[0] + menus[-1])
    return all(E.intersection(M) for M in menus)


def small():
    n = 3
    regions = [{x for x in subsets(n) if a >> x & 1} for a in range(256)]
    regions = [r for r in regions if convex(r)]
    checks = success = 0
    for A, B in product(regions, repeat=2):
        menus = [tuple(i for i, C in enumerate([A, B]) if x in C) for x in subsets(n)]
        if not all(menus):
            continue
        assert ends(menus)
        assert best(menus) <= 1
        checks += 1
    # Add a third region and evaluate incomparable overlaps.
    tested = 0
    for a, A in enumerate(regions):
        for b in range(a, len(regions)):
            B = regions[b]
            for C in regions[b:]:
                if len(A | B | C) != 8:
                    continue
                menus = [
                    tuple(i for i, H in enumerate([A, B, C]) if x in H)
                    for x in subsets(n)
                ]
                local = all(
                    chain_best([menus[x] for x in path]) <= 1 for path in chains(n)
                )
                assert local == ends(menus)
                assert best(menus) <= 2
                tested += 1
                success += int(local)
    print(
        "two-label covers, three-label covers up to order, chain pass",
        checks,
        tested,
        success,
    )


def array(bits, l, m):
    missing = [
        i for i in range(l) if not any((bits >> (m * i + j)) & 1 for j in range(m))
    ]
    ready = (
        []
        if missing
        else [j for j in range(m) if any((bits >> (m * i + j)) & 1 for i in range(l))]
    )
    return missing, ready


def axes(l, m):
    menus = []
    for x in subsets(l * m):
        missing, ready = array(x, l, m)
        menus.append(missing + [l + t for t in ready])
    assert ends(menus)
    assert best(menus) == l + m - 1
    assert max(chain_best([menus[x] for x in path]) for path in chains(l * m)) == 1
    return len(menus)


def paired(l, r, m):
    menus = []
    left = (1 << (l * m)) - 1
    right = (1 << (r * m)) - 1
    for x in subsets((l + r) * m):
        X, Y = x & left, x >> (l * m)
        lo, p = array(X, l, m)
        hi, q = array(right ^ Y, r, m)
        mid = [l + r + t for t in range(m) if (t in p or Y) and (t in q or X != left)]
        menus.append(lo + [l + j for j in hi] + mid)
    assert all(menus)
    assert all(
        convex([i for i, H in enumerate(menus) if j in H]) for j in range(l + r + m)
    )
    assert not ends(menus)
    opt = l + r + 2 * m - 2
    # Every explicit selector must reach the bound. Check all priority orders
    # using only their behavior on the two distinguished faces.
    for order in permutations(range(l + r + m)):
        f = [next(i for i in order if i in H) for H in menus]

        def lower_face(rows, offset, index):
            # Remove whole columns down to a singleton, then refill its
            # missing rows in the order forced by the selector.
            all_bits = (1 << (rows * m)) - 1
            y = all_bits
            cost = 0
            while y.bit_count() > rows:
                j = f[index(y)] - l - r
                assert 0 <= j < m
                z = y & ~sum(1 << (i * m + j) for i in range(rows))
                assert f[index(y)] != f[index(z)]
                y = z
                cost += 1
            col = (y & -y).bit_length() - 1
            y = 0
            for _ in range(rows):
                i = f[index(y)] - offset
                assert 0 <= i < rows
                z = y | 1 << (m * i + col)
                assert f[index(y)] != f[index(z)]
                y = z
                cost += 1
            assert cost == rows + m - 1
            return cost

        assert (
            lower_face(l, 0, lambda y: y)
            + lower_face(r, l, lambda y: left | ((right ^ y) << (l * m)))
            == opt
        )
    if (l + r) * m <= 3:
        assert best(menus) == opt
    return len(menus)


if __name__ == "__main__":
    small()
    print(
        "one array inputs",
        sum(axes(l, m) for l, m in ((1, 1), (1, 3), (2, 1), (2, 2), (3, 1))),
    )
    print(
        "two array inputs",
        sum(
            paired(l, r, m)
            for l, r, m in ((1, 1, 1), (1, 2, 1), (2, 1, 1), (2, 2, 2), (1, 2, 3))
        ),
    )
