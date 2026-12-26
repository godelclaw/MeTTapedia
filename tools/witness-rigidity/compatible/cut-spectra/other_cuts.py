"""All unordered cuts of Heawood and Grötzsch, including the empty cut.

Default mode uses Python's exact integers. Optional --flint cross-checks
on independently generated matrices using python-flint. Run without -O.
"""

import csv
from collections import Counter
from itertools import permutations, product
from math import gcd
import sys
from cut_spectra import proper, table

H = [
    (x - 1, 6 + y)
    for x in range(1, 8)
    for y in range(1, 8)
    if (x & y).bit_count() % 2 == 0
]
G = [
    e
    for i in range(5)
    for e in ((i, (i + 1) % 5), (i, 5 + (i + 1) % 5), (i, 5 + (i - 1) % 5), (5 + i, 10))
]


def symmetries():
    inc = {frozenset(x for x, y in H if y == j): j for j in range(7, 14)}
    for a, b, c in permutations(range(1, 8), 3):
        if a ^ b == c:
            continue
        p = [v - 1 for v in (a, b, a ^ b, c, a ^ c, b ^ c, a ^ b ^ c)]
        p += [inc[frozenset(p[x] for x, y in H if y == j)] for j in range(7, 14)]
        for q in (p, [(v + 7) % 14 for v in p]):
            assert sorted(q) == list(range(14))
            assert {tuple(sorted((q[x], q[y]))) for x, y in H} == set(H)
            yield tuple(q)


def rank_pair(rows):
    # The low bit pivot over F2 and first nonzero column over Q.
    idx = {c: i for i, c in enumerate(sorted(set.union(*rows.values())))}
    piv2 = {}
    pivq = {}
    for s in rows.values():
        u = sum(1 << idx[y] for y in s)
        while u:
            bit = u & -u
            if bit not in piv2:
                piv2[bit] = u
                break
            u ^= piv2[bit]
        v = {idx[y]: 1 for y in s}
        while v:
            j = min(v)
            if j not in pivq:
                pivq[j] = v
                break
            w = pivq[j]
            a, b = v[j], w[j]
            u = {k: b * v.get(k, 0) - a * w.get(k, 0) for k in v.keys() | w.keys()}
            g = gcd(*u.values())
            v = {k: t // g for k, t in u.items() if t}
    return len(piv2), len(pivq)


def orbit(mask, perms, full):
    out = set()
    for p in perms:
        z = sum(1 << w for v, w in enumerate(p) if mask >> v & 1)
        out.add(min(z, full ^ z))
    return out


def independent_colourings(n, edges):
    # Half assignments in the natural order, then direct crossing tests.
    mid = n // 2
    ix = [(x, y) for x, y in edges if x < mid and y < mid]
    jx = [(x - mid, y - mid) for x, y in edges if x >= mid and y >= mid]
    cross = [
        (min(x, y), max(x, y) - mid) for x, y in edges if min(x, y) < mid <= max(x, y)
    ]
    L = [
        bytes(x)
        for x in product(range(3), repeat=mid)
        if all(x[i] != x[j] for i, j in ix)
    ]
    R = [
        bytes(y)
        for y in product(range(3), repeat=n - mid)
        if all(y[i] != y[j] for i, j in jx)
    ]
    for x in L:
        for y in R:
            if all(x[i] != y[j] for i, j in cross):
                yield x + y


def verify(colours, side, n, answer):
    # Separate implementation of the flattening and rank calculation.
    from flint import fmpz_mat, nmod_mat

    pairs = {
        (
            sum(3**i * c for i, c in enumerate(x) if (side >> i) & 1),
            sum(3**i * c for i, c in enumerate(x) if not ((side >> i) & 1)),
        )
        for x in colours
    }
    r = sorted(set(x for x, y in pairs))
    c = sorted(set(y for x, y in pairs))
    mat = [[int((x, y) in pairs) for y in c] for x in r]
    assert (nmod_mat(mat, 2).rank(), fmpz_mat(mat).rank()) == answer


def main():
    crosscheck = "--flint" in sys.argv
    ps = set(symmetries())
    assert len(ps) == 336
    colours = list(proper(14, H))
    assert len(colours) == 2106 and not list(proper(11, G))
    if crosscheck:
        second = list(independent_colourings(14, H))
        assert sorted(second) == sorted(colours) and not list(
            independent_colourings(11, G)
        )
    data = {}
    hist = Counter()
    for mask in range(8192):
        if mask in data:
            continue
        a = [i for i in range(14) if mask >> i & 1]
        b = [i for i in range(14) if i not in a]
        orbit_set = orbit(mask, ps, 16383)
        assert not orbit_set.intersection(data) and min(orbit_set) == mask
        ranks = rank_pair(table(colours, a, b))
        if crosscheck:
            verify(second, mask, 14, ranks)
        for t in orbit_set:
            data[t] = (mask, len(orbit_set), *ranks)
        hist[(min(len(a), len(b)), *ranks)] += len(orbit_set)
    assert set(data) == set(range(8192))
    print("Heawood orbits", len(set(data.values())), file=sys.stderr)
    print("Heawood histogram by smaller side, F2, Q", file=sys.stderr)
    for k, v in sorted(hist.items()):
        print(*k, v, file=sys.stderr)
    print("Grötzsch has no proper 3-colouring. All ranks are zero.", file=sys.stderr)
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(
        [
            "graph",
            "side_mask",
            "smaller_side_size",
            "representative_mask",
            "orbit_size",
            "rank_F2",
            "rank_Q",
        ]
    )
    for t, (r, s, f, q) in sorted(data.items()):
        out.writerow(["Heawood", t, min(t.bit_count(), 14 - t.bit_count()), r, s, f, q])
    for t in range(1024):
        out.writerow(
            ["Groetzsch", t, min(t.bit_count(), 11 - t.bit_count()), "", "", 0, 0]
        )


if __name__ == "__main__":
    main()
