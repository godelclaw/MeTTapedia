"""Integer sums of squares for the local cost of one large middle face.

A section starts with D, its direction or plane, and prices in thousandths.
Each remaining row is the squared norm of a linear combination of words.
Each term gives a coefficient in millionths and the signed indices of the
letters, separated by dots. The empty word represents the unit quaternion.
"""

from collections import Counter
from itertools import combinations, product
from math import lcm
from pathlib import Path

from averaged_split import loop

R = (60, 53, 51, 54)
SCALE = 10**6
DEN = SCALE**2 * 256 * lcm(*(100 + x for x in R)) * 1000


def letter(base, axis):
    # The lexicographically ordered paths within each cell are a tree.
    if not base[axis] % 2 and not any(x % 2 for x in base[axis + 1 :]):
        return ()
    return (axis + 1 + sum(x * 4 ** (i + 1) for i, x in enumerate(base)),)


def advance(base, i):
    return tuple(x + (j == i) for j, x in enumerate(base))


def check(section):
    header, indices, *data = section[0].split()
    key = tuple(map(int, indices))
    assert header == "D" and len(key) in (1, 2)
    peak = tuple(4 if k in key else 2 for k in range(4))
    a = Counter()
    for x in product(*(range(d) for d in peak)):
        for i, j in combinations([k for k in range(4) if x[k] + 1 < peak[k]], 2):
            left = letter(x, i) + letter(advance(x, i), j)
            right = letter(x, j) + letter(advance(x, j), i)
            a[()] += DEN
            a[loop(left, right)] -= DEN

    def mean(base, i, sign, u, v):
        # Add u*|M|^2 - v*<V,M>, V=sign in the chosen root gauge.
        q = []
        for bits in product(range(2), repeat=4):
            x = tuple(b + y for b, y in zip(bits, base))
            q.append(letter(x, i) + letter(advance(x, i), i))
        assert u % 256 == v % 16 == 0
        for p in q:
            a[loop(p, ())] -= v // 16 * sign
            for t in q:
                a[loop(p, t)] += u // 256

    origin = (0,) * 4
    if len(key) == 1:
        i = key[0]
        u = int(data[0]) * DEN // 1000
        assert u >= 0 and u % 10000 == 0
        mean(origin, i, 1, u, 0)
        a[()] -= u // 10000 * R[i] ** 2
    else:
        i, j = key
        sites = (
            origin,
            advance(advance(origin, i), i),
            advance(advance(origin, j), j),
            origin,
        )
        assert len(data) == 4
        for n, (x, k, price) in enumerate(zip(sites, key * 2, map(int, data))):
            assert 0 <= price <= 2150
            v = price * (DEN // 1000)
            assert v % (100 + R[k]) == 0
            # The secant below sqrt(t) on [(R/100)^2,1].
            unit = v // (100 + R[k])
            a[()] += unit * R[k]
            mean(x, k, -1 if n == 3 else 1, unit * 100, v)

    for line in section[1:]:
        seen = []
        for item in line.split():
            c, *w = map(int, item.split("."))
            w = tuple(w)
            assert all(1 <= abs(i) <= 1024 for i in w)
            a[()] -= c * c * (DEN // SCALE**2)
            for d, t in seen:
                a[loop(w, t)] -= 2 * c * d * (DEN // SCALE**2)
            seen.append((c, w))
    value = a.pop(()) - sum(map(abs, a.values()))
    return key, value


def main():
    lines = (
        Path(__file__).with_name("averaged_sector_rows.txt").read_text().splitlines()
    )
    offsets = [i for i, t in enumerate(lines) if t.startswith("D ")] + [len(lines)]
    expected = [(k,) for k in range(4)] + list(combinations(range(4), 2))
    assert offsets[0] == 0 and len(offsets) == len(expected) + 1
    for target, start, stop in zip(expected, offsets, offsets[1:]):
        key, value = check(lines[start:stop])
        assert key == target and 100 * value >= 174 * DEN
        print(key, stop - start - 1, "rows, lower bound", value / DEN)


if __name__ == "__main__":
    main()
