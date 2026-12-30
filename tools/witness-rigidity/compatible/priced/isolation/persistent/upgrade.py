"""Exhaustive maximal edge families and independent star constructions."""
from itertools import combinations
from functools import reduce
from operator import and_


def check(n):
    size = int.bit_count
    masks = range(2**n)
    at_least = {r: [sum(1 << x for x in masks if size(x & y) >= r)
                    for y in masks] for r in range(1, n+2)}
    count = tight = failures = 0
    for code in range(1, 2**(2**n)):
        rows = [z for z in masks if code >> z & 1]
        d = max(map(size, rows))
        common = size(reduce(and_, rows))
        for r in range(1, min(map(size, rows))+1):
            edges = reduce(and_, (at_least[r][z] for z in rows))
            costs = [size(x) for x in masks if not edges & ~at_least[r+1][x]]
            if common >= r:
                assert not costs
                failures += 1
                continue
            bound = (d-r+3)**2 // 4 + r-1
            assert costs and min(costs) <= bound
            tight += min(costs) == bound
            count += 1
    print(n, count, "families with multiplicity,", tight, "tight,", failures,
          "impossible with a large intersection")


def stars(r, d):
    k = (d-r+4)//2
    ell = d-r+2-k
    extras = set(range(-r+1, 0))
    cores = set(range(k))
    rows = []
    edges = [extras | {i, j} for i, j in combinations(cores, 2)]
    for i in cores:
        group = {(i, j) for j in range(ell)}
        rows.append(extras | (cores-{i}) | group)
        edges.extend(extras | {i, x} for x in group)
    assert set.intersection(*rows) == extras
    assert all(len(z) == d for z in rows)
    assert all(len(e) == r+1 and all(len(e & z) >= r for z in rows) for e in edges)
    assert len(set.union(*edges)) == (d-r+3)**2 // 4 + r-1


if __name__ == "__main__":
    for n in range(1, 5):
        check(n)
    for r in range(1, 10):
        for d in range(r, 41):
            stars(r, d)
    print("Matching constructions for r = 1 to 9 and r <= d <= 40")
