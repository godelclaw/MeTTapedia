"""Direct tests of which sets of queries are essential at each center."""
from itertools import product
from math import comb
from peeling import subsets


def peel(f, s, z):
    # At center z, append a query i to any earlier set on which d agrees.
    words = [d ^ z for d in f]
    reachable = {0}
    for t in range(s+1):
        if t in reachable:
            for d in words:
                if not d & t:
                    u = d
                    while u:
                        reachable.add(t | (u & -u))
                        u &= u-1
    return reachable


def test(n):
    s = 2**n-1
    masks = range(s+1)
    whole = set(masks)
    families = cases = exceptions = 0
    for keep in product((False, True), repeat=len(whole)):
        low = {d for d in whole if keep[d]}
        if 0 not in low or s in low or any(t not in low for d in low for t in subsets(d)):
            continue
        families += 1
        u = whole-low
        f = u | {0}
        mandatory = s
        for d in u:
            mandatory &= d
        base = peel(f, s, 0)
        for z in whole:
            cases += 1
            g = peel(f, s, z)
            assert base <= g
            assert g == {y for y in whole if (y & ~z) in base and
                         (y & z & mandatory).bit_count() <= 1}
            exceptions += sum((y & ~z) in base and y not in g for y in whole)
            blind = sum(sum(not (d ^ z) & e for d in f) for e in whole if
                        all(((d ^ z) & e).bit_count() != 1 for d in f))
            assert len(whole)-blind >= len(g)-len(f)
    print("sites, upper families, centers tested, failed zero-site-only predictions",
          n, families, cases, exceptions)


def thresholds(n):
    s = 2**n-1
    for k in range(n-1):
        f = {d for d in range(s+1) if d.bit_count() > k or d == 0}
        for z in range(s+1):
            g = peel(f, s, z)
            m = n-z.bit_count()
            assert g == {y for y in range(s+1) if (y & ~z).bit_count() <= n-k}
            assert len(g) == 2**(n-m)*sum(comb(m, i) for i in range(n-k+1))
            assert max(map(int.bit_count, g)) == n-m+min(m, n-k)
    if n >= 2:
        assert s not in peel({0, s}, s, s)  # outermost threshold needs the pair test
    print("sites, threshold-center pairs", n, (n-1)*2**n)


if __name__ == "__main__":
    for n in range(1, 5):
        test(n)
    for n in range(2, 8):
        thresholds(n)
