"""Trace densities, tied cubes and top slack on all small downsets."""
from itertools import product
from peeling import subsets, close


def test(n):
    s = (1 << n)-1
    ground = range(s+1)
    whole = set(ground)
    cubes = [set(subsets(r)) for r in ground]
    bits = [1 << i for i in range(n)]
    families = equal = proper = tied = 0
    for keep in product((False, True), repeat=len(ground)):
        f = {d for d in ground if keep[d]}
        closed = {close(t, f) for t in ground}
        g = {s ^ y for y in ground if close(y, f) == s}
        singletons = sum(i for i in bits if i in f)
        loss = len(ground)-sum(len(f & cubes[j]) for j in closed)
        slack = len(g)-len(f)
        assert (loss == slack) == all(
            f & cubes[j] == cubes[singletons] for j in closed-{s})
        families += 1
        equal += loss == slack
        if not (0 in f and s in f and s):
            continue
        low = whole-(f-{0})
        if any(cubes[d] - low for d in low):
            continue
        proper += 1
        inside = {d for d in low if all(d ^ i in low for i in bits)}
        assert closed == inside | {s}
        assert loss == slack == len(low-inside)-1
        costs = [len(f ^ c) for c in cubes]
        assert min(costs) == min(costs[0], costs[s]) == min(len(f), len(low))-1
        for r in range(1, s):
            projected = {t & r for t in low}
            lift = {t for t in ground if t & r in projected}
            valid = 2*len(low) == len(whole) and low == lift
            assert (costs[r] == min(costs)) == valid
            tied += valid
    print("sites, families, equal losses, downsets, tied intermediate cubes",
          n, families, equal, proper, tied)


if __name__ == "__main__":
    for n in range(5):
        test(n)
