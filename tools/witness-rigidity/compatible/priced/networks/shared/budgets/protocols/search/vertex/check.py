"""An integer leaf certificate for returning a vertex without disclosing the local data."""

from collections import Counter
from itertools import combinations, permutations
from fractions import Fraction

E = list(combinations(range(4), 2))
P = {
    (9, 1): 5751,
    (11, 1): 17048,
    (25, 1): 1344,
    (30, 1): 3702,
    (31, 1): 11072,
    (59, 1): 15652,
    (63, 1): 16932,
    (3, 7): -3834,
    (7, 7): -448,
    (11, 7): -17048,
    (30, 7): -1896,
    (31, 7): -5164,
    (52, 7): -448,
    (55, 7): -5324,
    (63, 7): -5644,
}


def act(x, p):
    return sum(1 << j for i, j in enumerate(p) if x >> i & 1)


def scores():
    out = Counter()
    for p in permutations(range(4)):
        edge = [E.index(tuple(sorted((p[i], p[j])))) for i, j in E]
        for (t, T), a in P.items():
            key = (act(t, edge), act(T, p))
            assert out.setdefault(key, a) == a
    assert sum(out.values()) == 499016
    assert all(t & 7 or not T & 1 for t, T in out)
    return out


def bd(z):
    T = 0
    for j, (u, v) in enumerate(E):
        if z >> j & 1:
            T ^= 1 << u | 1 << v
    return T


def caps(rows, H, w):
    # All columns violating vertex zero for this star span.
    # Star first-bit parity must be zero at charge {0}.
    cols = Counter()
    for t in range(64):
        if t & 7 not in H:
            continue
        for b in range(64):
            if (b & 7).bit_count() % 2:
                continue
            val = tuple(w[t, 1 ^ bd(b ^ (x & t))] for x in rows)
            cols[val] += 1
    score = [0] * (1 << len(rows))
    for v, n in cols.items():
        sums = [0]
        for a in v:
            sums += [z + a for z in sums]
        for i, z in enumerate(sums):
            if z > 0:
                score[i] += z * n
    return max(score)


def perps(U):
    return tuple(s for s in range(8) if all((s & u).bit_count() % 2 == 0 for u in U))


def main():
    w = scores()
    spaces = {perps(perps([i for i in range(8) if k >> i & 1])) for k in range(256)}
    assert len(spaces) == 16
    best = 0
    for U in sorted(spaces, key=lambda v: (len(v), v)):
        H = perps(U)
        if len(U) <= 2:
            cap = caps([u | x << 3 for u in U for x in range(8)], H, w)
        else:
            # Relax Bob's common columns separately for each star row.
            cap = sum(caps([u | x << 3 for x in range(8)], H, w) for u in U)
        print(U, H, cap)
        best = max(best, cap)
    assert best == 2187264
    mass = sum(
        w[t, 1 ^ bd(b ^ (x & t))]
        for x in range(64)
        for b in range(64)
        for t in range(64)
    )
    assert mass == 512 * 499016 and 116 * best < mass <= 117 * best
    print(mass, best, Fraction(mass, best), "at least 117 leaves")


if __name__ == "__main__":
    main()
