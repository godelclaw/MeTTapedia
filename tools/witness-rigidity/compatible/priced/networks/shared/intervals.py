"""Finite controls for projected boxes and unambiguous partitions."""

from functools import lru_cache
from itertools import product
from math import prod


def fits(c, x):
    return all(a == "*" or a == b for a, b in zip(c, x, strict=True))


def strings(n, abc="01"):
    return ["".join(z) for z in product(abc, repeat=n)]


def check_sections(m, s):
    # A subcube of the original bits may project to an empty set on a section.
    count = 0
    for c in strings(m * s, "01*"):
        cost = 0
        for z in product(range(s), repeat=m):
            live = [i * s + j for i, j in enumerate(z)]
            forced = [i for i in range(s * m) if i not in live]
            active = all(c[i] != "0" for i in forced)
            projection = "".join(c[i] for i in live)
            for y in strings(m):
                x = list("1" * (m * s))
                for i, b in zip(live, y, strict=True):
                    x[i] = b
                assert fits(c, x) == (active and fits(projection, y))
            if active:
                cost += s ** projection.count("0")
        assert cost <= s**m
        count += 1
    return count


def bitset(points):
    return sum(1 << int(x, 2) for x in points)


def four_bits_or_fewer(n, price):
    assert 1 <= n <= 4
    catalog = [[] for _ in range(2**n)]
    for c in strings(n, "01*"):
        members = [x for x in strings(n) if fits(c, x)]
        mask = bitset(members)
        for x in members:
            catalog[int(x, 2)].append((mask, price ** c.count("0")))

    @lru_cache(None)
    def check(remaining):
        if not remaining:
            return 0
        first = (remaining & -remaining).bit_length() - 1
        return min(
            w + check(remaining ^ a) for a, w in catalog[first] if (remaining & a) == a
        )

    return check


def all_two_bit_rules():
    for s in (1, 2):
        lifted = four_bits_or_fewer(2 * s, 1)
        priced = four_bits_or_fewer(2, s)

        def read(x):
            return int("0" not in x[:s]) * 2 + int("0" not in x[s:])

        for truth in range(16):
            pts = [x for x in strings(2 * s) if truth >> read(x) & 1]
            assert lifted(bitset(pts)) == priced(truth)


covers = {
    3: ["10*", "*10", "0*1", "111"],
    4: ["1**0", "*001", "001*", "01**", "11*1", "1011"],
    5: [
        "1**00",
        "**001",
        "*001*",
        "001**",
        "01**0",
        "11*10",
        "1*101",
        "*1011",
        "1011*",
        "011*1",
        "11111",
    ],
}


def check_labels(m, k):
    cubes = covers[m]
    assert all(sum(fits(c, x) for c in cubes) == ("1" in x) for x in strings(m))
    cost = sum(k ** c.count("0") for c in cubes)
    assert cost == {3: 3 * k + 1, 4: 2 * k * k + 3 * k + 1, 5: 5 * k * k + 5 * k + 1}[m]
    labels = {}
    for x in product(strings(m), repeat=k):
        y = "".join(min(v) for v in zip(*x, strict=True))
        if "1" not in y:
            continue
        c = next(c for c in cubes if fits(c, y))
        key = (
            c,
            tuple(
                next(i for i in range(k) if x[i][j] == "0")
                for j in range(m)
                if c[j] == "0"
            ),
        )
        labels.setdefault(key, set()).add(x)
    assert len(labels) == cost
    for points in labels.values():
        assert len(points) == prod(len(set(w)) for w in zip(*points, strict=True))


if __name__ == "__main__":
    print(
        "Box checks",
        sum(check_sections(m, s) for m, s in [(1, 3), (2, 2), (2, 3), (3, 2)]),
    )
    all_two_bit_rules()
    for m in covers:
        for k in (2, 3):
            check_labels(m, k)
    print("All 16 two-bit rules at sizes 1 and 2, and six common-item tables passed")
