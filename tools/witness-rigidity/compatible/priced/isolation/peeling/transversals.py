"""Direct optimization over all completions and all input families in small cubes."""
from itertools import product
from math import comb
from peeling import subsets


def direct(n):
    s = 2**n-1
    ground = range(s+1)
    count = ties = 0
    for r in ground:
        fibres = [[i for i in ground if i & r == d] for d in subsets(r)]
        graphs = [set(g) for g in product(*fibres)]
        for keep in product((False, True), repeat=len(ground)):
            f = {d for d in ground if keep[d]}
            trace = {d & r for d in f}
            target = len(f)+len(fibres)-2*len(trace)
            assert min(len(f ^ g) for g in graphs) == target
            for g in graphs:
                count += 1
                exact = len(f ^ g) == target
                ties += exact
                assert exact == (trace == {d & r for d in f & g})
    print("sites, family-graph pairs, best for fixed free sites", n, count, ties)


def thresholds(n):
    s = 2**n-1
    for l in range(1, n//2+1):
        f = {d for d in range(s+1) if (s ^ d).bit_count() <= l or d == 0}
        target = len(f)-comb(2*l, l)-2
        opts = set()
        for r in range(s+1):
            t = {d & r for d in f}
            size = r.bit_count()
            assert len(t) == sum(comb(size, i) for i in range(l+1))+(l < size)
            d = len(f)+2**size-2*len(t)
            assert d >= target
            if d == target:
                opts.add(size)
        assert opts == ({2*l} if l == 1 else {2*l-1, 2*l})
    print("sites, thresholds, last minimum", n, n//2, target)


if __name__ == "__main__":
    for n in range(4):
        direct(n)
    for n in range(2, 11):
        thresholds(n)
