"""Check both support candidates against every family, using integer arithmetic."""
from fractions import Fraction
from itertools import product
from math import comb
from peeling import subsets


def radius(r):
    k = r // 2
    return Fraction(2**r * (k+1), (r+1)*comb(r, k))


def test(n):
    ambient = range(2**n)
    cubes = [set(subsets(t)) for t in ambient]
    rad = list(map(radius, range(n+1)))
    peak = Fraction()
    proper = alone = 0
    for keep in product((False, True), repeat=len(ambient)):
        f = {d for d in ambient if keep[d]}
        support = 0
        for d in f:
            support |= d
        g = {0}
        for t in sorted(cubes[support] - {0}):
            if any((e & t).bit_count() == 1 and (t ^ (e & t)) in g for e in f):
                g.add(t)
        s = len(g)-len(f)
        cost = min(len(f ^ c) for c in cubes)
        candidate = min(len(f ^ c) for c in (cubes[0], cubes[support]))
        assert 0 <= cost <= candidate
        if not s:
            assert candidate == 0
            continue
        proper += 1
        alone += cost < candidate
        peak = max(peak, Fraction(cost, s))
        edges = cubes[support]-g
        r = support.bit_count()
        if not edges:
            assert candidate <= s
            continue
        d = min(map(int.bit_count, edges))
        assert d >= 2
        rim = {t for t in g if any((t | (1 << j)) in edges for j in range(n))}
        assert len(g) <= len(rim)*2**d
        assert min(len(g), 2**r-len(g)) <= rad[r]*len(rim)
        assert candidate <= min(2**(d+1), 1+rad[r]*d/(d-1))*s
        for k in range(1, r+1):
            assert candidate <= max(2**(k+1), 1+rad[r]*Fraction(k+1, k))*s
    print("sites, noncubes, better third cube, maximum distance per excess",
          n, proper, alone, peak)


if __name__ == "__main__":
    for n in range(5):
        test(n)
    for n in range(1001):
        # The classical elementary bounds 333/106 < pi < 355/113 suffice here.
        assert Fraction(333*n, 848) <= radius(n)**2 <= Fraction(355*(n+4), 904)
    print("rational radius bounds through dimension 1000")
