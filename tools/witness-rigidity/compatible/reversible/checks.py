"""Direct checks of moving-set selection with a rotation and a transposition."""

from itertools import combinations, product
from math import comb


def sets(n, k):
    return [frozenset(s) for s in combinations(range(n), k)]


def move(s, n, action):
    if action or n == 1:
        return frozenset((i + 1) % n for i in s)
    return frozenset(1 - i if i < 2 else i for i in s)


def explore(size, changes, initial, delta):
    pending = [(initial, 0)]
    visited = set()
    support = [set() for _ in range(size)]
    while pending:
        t, u = pending.pop()
        if (t, u) in visited:
            continue
        visited.add((t, u))
        support[u].add(t)
        for a in range(2):
            pending.append((changes[t, a], delta[2 * u + a]))
    return support


def profile(worlds, support, answers):
    offered = {w: set() for w in worlds}
    for block, out in zip(support, answers):
        for w in block:
            assert out in w
            offered[w].add(out)
    assert all(offered.values())
    return max(map(len, offered.values()))


def all_small(n, k, cap):
    # Enumerate deterministic transition tables on at most cap states.
    # A start state can always be renamed to 0. Unreachable states
    # can be deleted when searching for a minimum.
    worlds = sets(n, k)
    changes = {(s, a): move(s, n, a) for s in worlds for a in range(2)}
    patterns = set()
    count = valid = rigid = 0
    for m in range(1, cap + 1):
        for delta in product(range(m), repeat=2*m):
            count += 1
            support = explore(m, changes, worlds[0], delta)
            if not all(support):
                continue
            choices = [frozenset.intersection(*block) for block in support]
            if not all(choices):
                continue
            valid += 1
            best = min(profile(worlds, support, a) for a in product(*choices))
            if min(comb(n, k + 1 - best), comb(n, k)) == m:
                rigid += 1
                length = len(choices[0])
                assert len(set(choices)) == m
                assert set(choices) == set(sets(n, length))
                for u, t in enumerate(choices):
                    assert support[u] == {w for w in worlds if t <= w}
                    for a in range(2):
                        assert choices[delta[2*u + a]] == move(t, n, a)
            for block, intersection in zip(support, choices):
                assert len(intersection) + best > k
            patterns.add((m, best, frozenset(frozenset(v) for v in support)))
    checks = 0
    for b in range(1, k+1):
        for r in range(1, cap+1):
            candidates = [p for m, limit, p in patterns if m <= r and limit <= b]
            sizes = [l for l in range(1, k+1) if l+b > k and comb(n, l) <= r]
            assert bool(candidates) == bool(sizes)
            assert bool(sizes) == (min(comb(n, k+1-b), comb(n, k)) <= r)
            peak = max((max(map(len, p)) for p in candidates), default=0)
            base = max((min(map(len, p)) for p in candidates), default=0)
            expected = max((comb(n-l, k-l) for l in sizes), default=0)
            assert base == peak == expected
            for mask in range(1 << len(worlds)):
                marks = {w for j, w in enumerate(worlds) if mask >> j & 1}
                some = any(all(marks & block for block in p) for p in candidates)
                design = any(all(any(d <= z for z in marks) for d in sets(n, l))
                             for l in sizes)
                assert some == design
                checks += 1
    return count, valid, rigid, checks


def carried(n, k, l):
    worlds = sets(n, k)
    states = sets(n, l)
    ids = {x: j for j, x in enumerate(states)}
    delta = [ids[move(s, n, a)] for s in states for a in range(2)]
    changes = {(s, a): move(s, n, a) for s in worlds for a in range(2)}
    support = explore(len(states), changes, worlds[0], delta)
    assert profile(worlds, support, list(map(min, states))) == k+1-l
    for t, block in zip(states, support):
        assert block == {w for w in worlds if t <= w}
        assert len(block) == comb(n-l, k-l)
    return sum(map(len, support))


def main():
    stats = [all_small(n, k, n) for n in range(2, 5) for k in range(1, n)]
    total, valid, rigid, checks = map(sum, zip(*stats))
    print(f"{total} tables, {valid} reachable and solvable, {rigid} tight, {checks} marked-family tests")
    cases = [carried(n, k, l) for n in range(1, 10)
             for k in range(1, n+1) for l in range(1, k+1)]
    print(f"{len(cases)} subset controllers and {sum(cases)} reachable world-state pairs")
    for k in range(4, 101):
        assert 3 * comb(k+2, 3) == k * comb(k+2, 2)
    assert comb(16, 8) == 12870 and comb(16, 3) == 560


if __name__ == "__main__":
    main()
