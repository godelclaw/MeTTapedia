"""Direct closure, ordered queries and boundary counts on small Boolean cubes."""
from itertools import product


def subsets(s):
    t = s
    while t:
        yield t
        t = (t-1) & s
    yield 0


def close(y, edges):
    while True:
        before = y
        for e in edges:
            if (e & ~y).bit_count() == 1:
                y |= e
        if before == y:
            return y


def check(n):
    s = (1 << n)-1
    ground = list(range(s+1))
    cubes = [set(subsets(t)) for t in ground]
    bits = [1 << i for i in range(n)]
    tests = ties = top_ties = full = sharp = 0
    excess = 0
    for keep in product((False, True), repeat=len(ground)):
        f = {d for d in ground if keep[d]}
        tests += 1
        support = 0
        for d in f:
            support |= d
        closure = [close(y, f) for y in ground]
        closed = set(closure)
        deficit = 1 << n
        for a in ground:
            if all((e & a).bit_count() != 1 for e in f):
                assert s ^ a in closed
                deficit -= sum(not d & a for d in f)
        local = 0
        for j in closed:
            induced = f & cubes[j]
            gens = {y for y in cubes[j] if closure[y] == j}
            assert all(close(y, induced) == j for y in gens)
            assert len(gens) >= len(induced)
            local += len(gens)-len(induced)
        assert deficit == local >= 0
        # Reach every possible transcript support by appending an oracle
        # which disagrees on the new question only among questions so far.
        reachable = {0}
        for t in ground:
            if t in reachable:
                for d in f:
                    if not d & t:
                        reachable.update(t | i for i in bits if i & d)
        peel = {s ^ y for y in ground if closure[y] == s}
        shat = {y for y in ground if {y & d for d in f} == cubes[y]}
        assert shat <= peel == reachable
        assert len(f) <= len(shat) <= len(peel) <= len(f)+deficit
        assert (len(peel) == len(f)) == (f == cubes[support]) == (deficit == 0)
        ties += len(shat) == len(f)
        top_ties += len(peel) == len(f)
        excess = max(excess, len(peel)-len(shat))
        stopped = {z for z in ground if z and all((z & d).bit_count() != 1 for d in f)}
        assert peel == {y for y in ground if not stopped & cubes[y]}
        if not stopped:
            continue
        rim = {y for y in peel if any(y | i not in peel for i in bits)}
        fixed = {y for y in ground if close(y, stopped) == y}
        assert {s ^ d for d in f} <= fixed
        assert not fixed & rim
        for j in fixed - peel:
            edges = cubes[j] & stopped
            e = min(edges, key=int.bit_count)
            bases = {y for y in rim if close(y, stopped) == j}
            assert {e ^ i for i in bits if i & e} <= {y & e for y in bases}
        k = min(map(int.bit_count, stopped))
        assert k*len(fixed-peel) <= len(rim)
        assert (k-1)*len(rim) <= k*(len(peel)-len(f))
        if support == s:
            full += 1
            assert k >= 2 and len(rim) <= 2*deficit
            sharp += len(rim) == 2*deficit
    print("sites, filters, shattered ties, peelable ties, max excess,",
          "full support with obstruction, sharp factor-two cases",
          n, tests, ties, top_ties, excess, full, sharp)


if __name__ == "__main__":
    for n in range(5):
        check(n)
