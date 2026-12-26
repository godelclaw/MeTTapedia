"""An exact small-support test for the rank gap, using only degree four."""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement

from layers import P, parity


def relations():
    fibers = defaultdict(list)
    for indices in combinations_with_replacement(range(len(P)), 4):
        t = [P[i] for i in indices]
        key = tuple(tuple(sorted(col)) for col in zip(*t))
        fibers[key].append((indices, sum(map(parity, t)) % 2))

    by_support = defaultdict(set)
    for fiber in fibers.values():
        for (u, p), (v, q) in combinations(fiber, 2):
            footprint = frozenset(u + v)
            if len(footprint) > 7:
                continue
            # Cancel common letters. Degree-four differences may still
            # contain a common factor even if a relation has degree three.
            a, b = Counter(u), Counter(v)
            pos, neg = (
                tuple(sorted((a - b).elements())),
                tuple(sorted((b - a).elements())),
            )
            by_support[footprint].add((min(pos, neg), max(pos, neg), p ^ q))
    return by_support


def small():
    by_support = relations()
    candidates = set()
    for s, rels in by_support.items():
        if any(odd for a, b, odd in rels):
            assert len(s) >= 6
            candidates.add(s)
            if len(s) == 6:
                candidates.update(s | {i} for i in range(len(P)))

    cnt = Counter()
    for s in candidates:
        local = set()
        for k in range(1, len(s) + 1):
            for subset in combinations(s, k):
                local.update(by_support.get(frozenset(subset), ()))
        assert len(local) == 1
        ((a, b, odd),) = local
        assert odd and len(a) == len(b) == 3
        assert len(set(a + b)) == 6
        cnt[len(s)] += 1
    assert cnt == {6: 160, 7: 2880}
    print(sorted(cnt.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for the test")
    small()
