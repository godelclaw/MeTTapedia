"""Independent finite tests for the two price sequences and the partition attaining them."""

from math import comb
from intervals import four_bits_or_fewer, strings, fits


def odd_partition(m):
    assert m % 2
    a, b = ["*"], ["0", "1"]
    for _ in range(m // 2):
        a, b = (
            [x + "*0" for x in a] + [x + "*1" for x in b],
            [x + "10" for x in a] + [x + y for x in b for y in ("0*", "11")],
        )
    return [x for x in a + b if x.count("1") % 2]


def pieces(m):
    if m % 2:
        return odd_partition(m)
    return [x[:-1] for x in odd_partition(m + 1) if x[-1] != "1"]


def predicted(s, m):
    a, b = (2, 1) if m % 2 else (0, s + 1)
    for _ in range(m):
        a, b = b, b + s * a
    return a


def words(m):
    cubes = pieces(m)
    assert len(set(cubes)) == len(cubes)
    # Check disjointness and coverage without enumerating all pairs.
    seen = set()
    for c in cubes:
        assert abs(c.count("*") - c.count("0")) == 1 - m % 2
        for vals in strings(c.count("*")):
            bits = iter(vals)
            x = "".join(next(bits) if t == "*" else t for t in c)
            assert "1" in x and x not in seen and fits(c, x)
            seen.add(x)
    assert len(seen) == 2**m - 1
    return cubes


def check(s, m, cubes):
    d = predicted(s, m)
    assert d == sum(s ** c.count("0") for c in cubes)
    extra = 1 - m % 2
    w = [1, s - s * s]
    for _ in range(m):
        w.append(s * w[-2] - w[-1])
    scale = s**extra
    assert sum(comb(m, j) * w[j + extra] for j in range(m)) == scale * d
    for b in range(m + 1):
        for c in range(m - b + 1):
            mass = sum(comb(c, j) * w[j + b + extra] for j in range(c + 1))
            assert mass <= scale * s**b
            if abs(b - c) == extra:
                assert mass == scale * s**b
    if 1 <= m <= 4:
        all_but_zero = (1 << (2**m)) - 2
        assert four_bits_or_fewer(m, s)(all_but_zero) == d
    if s == 2:
        assert d == 2**m - 1


if __name__ == "__main__":
    for m in range(14):
        cubes = words(m)
        for s in (2, 3, 4, 5, 7, 10, 31):
            check(s, m, cubes)
        print("Blocks, width 3, width 10", m, predicted(3, m), predicted(10, m))
    # At unit price, the top interval splitting inequality can fail.
    assert predicted(1, 3) == 4 and four_bits_or_fewer(3, 1)(254) == 3
