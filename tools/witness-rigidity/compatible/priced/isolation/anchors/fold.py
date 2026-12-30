"""An independent check of the five-bit projection and palette packing."""

from collections import Counter
from itertools import product

from cycle import feasible


def project(y):
    val = 0
    for i, a in enumerate([0, 16, 6, 26, 11, 25, 13, 19]):
        if y >> i & 1:
            val ^= a
    return val


def colors(y):
    return {project(y) ^ j for j in (0, 3, 5, 9, 14)}


def main():
    edges = [(i, (i+1) % 8) for i in range(8)]
    changes = {i for i in range(1, 256) if feasible(edges, i)}
    images = {project(i) for i in changes}
    assert {t for t in images if t < 16} == {1, 2, 4, 8, 15}
    assert len(images) == 13
    hits = Counter()
    for y in range(256):
        assert len(colors(y)) == 5
        hits.update(colors(y))
        assert not any(colors(y) & colors(y ^ w) for w in changes)
    assert hits == Counter({i: 40 for i in range(32)})
    for k in range(1, 35):
        q, a = 32**k, 5**k
        b = q//a + 1
        assert (b-1)*a <= q < b*a and q < 2**(5*k+1)
        if k <= 3:
            assert q*(q-a)**(b*(5*k+1)) < q**(b*(5*k+1))
    # A finite non-product covering control. Each two-plane palette has
    # 25 colors among 1024. Greedy choice suffices to hit all palettes.
    representatives = {project(i): i for i in range(256)}
    assert len(representatives) == 32
    palettes = [set(product(colors(i), colors(j)))
                for i, j in product(representatives.values(), repeat=2)]
    chosen = []
    while palettes:
        count = Counter(v for row in palettes for v in row)
        c = min(count, key=lambda a: (-count[a], a))
        chosen.append(c)
        palettes = [row for row in palettes if c not in row]
    k = 32
    ratio = 8**k / ((32**k//5**k+1)*(5*k+1))
    assert ratio > 7
    print(len(images), "directions,", len(hits), "colors of load 40,",
          len(chosen), "greedy pairs, factor", round(ratio, 4), "at 32")


if __name__ == "__main__":
    main()
