"""Exhaustive short paths, sharing and repeats, Hamming balls and local degrees."""
from itertools import product
from math import comb
from random import Random


def trees(n, depth):
    yield None
    if depth:
        smaller = list(trees(n, depth-1))
        yield from product([1 << i for i in range(n)], smaller, smaller)


def path(tree, word):
    seen = 0
    while tree is not None:
        site, low, high = tree
        seen |= site
        tree = high if site & word else low
    return seen


def subsets(x):
    a = x
    while a:
        yield a
        a = (a-1) & x
    yield 0


def check_cost(p, n):
    size = int.bit_count
    for d in range(n+1):
        for k in range(d+1):
            sites = 0
            deg = {}
            for a, s in enumerate(p):
                if size(s) > d or size(a) > k:
                    continue
                sites |= s
                if size(a) == k and not a & ~s:
                    for b in subsets(a):
                        deg[b] = deg.get(b, 0) + 1
            assert size(sites) <= sum(comb(d, j+1) for j in range(k+1))
            for b, count in deg.items():
                assert count <= comb(d-size(b), k-size(b))


def check_edges(p, n, t):
    size = int.bit_count
    words = range(2**n)
    low = [a for a in words if size(a) <= t]
    core = 0
    for a in low:
        if size(a) < t:
            core |= p[a]
    count = 0
    for e in words:
        good = all(size(e & p[a] & ~a) > t for a in low)
        if n <= 4:
            # Compare actual transcripts with every permissible high word.
            high = [b for b in words if size(e & ~b) <= t]
            collisions = any(not (a ^ b) & p[a] for a in low for b in high)
            assert good == (not collisions)
            for r in words:
                assert (size(e & r) > 2*t) == {a & r for a in low}.isdisjoint(b & r for b in high)
        if not good:
            continue
        assert size(e & core) >= 2*t
        if size(e & core) == 2*t:
            count += 1
            for b in subsets(e & core):
                if size(b) == t:
                    assert not b & ~p[b]
                    for a in low:
                        if not b & (p[a] & ~a):
                            assert e & (p[a] & ~a) & ~core
    return count


def random_tree(n, depth, rng):
    if depth:
        return (1 << rng.randrange(n), random_tree(n, depth-1, rng),
                random_tree(n, depth-1, rng))
    return None


def main():
    n = 4
    profiles = set()
    for count, tree in enumerate(trees(n, 3), 1):
        profiles.add(tuple(path(tree, a) for a in range(2**n)))
    total = 0
    for p in profiles:
        check_cost(p, n)
        total += check_edges(p, n, 1)
    print(count, "trees,", len(profiles), "distinct path tables,", total, "tight incidences")
    n = 8
    rng = Random(113)
    total = 0
    for _ in range(180):
        # Query four core sites, then use a random tree on the actual word
        # only if two positives were detected there.
        branches = [random_tree(n, 9, rng) for _ in range(16)]
        p = [15 | path(branches[a & 15], a) if (a & 15).bit_count() >= 2 else 15
             for a in range(2**n)]
        check_cost(p, n)
        total += check_edges(p, n, 2)
    assert total > 0
    print(total, "tight incidences on random trees at t=2")
    for t in (1, 2, 3):
        n = 2*t+3
        core = 2**(2*t)-1
        p = [core | (7 << (2*t) if (a & core).bit_count() == t else 0)
             for a in range(2**n)]
        check_cost(p, n)
        assert check_edges(p, n, t) == 7
    print("Three private completions, all nonempty tails, t = 1, 2, 3")


if __name__ == "__main__":
    main()
