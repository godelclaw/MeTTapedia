"""Enumerate the possible repeated supports without assuming local disjointness."""
from itertools import combinations, combinations_with_replacement
from collections import Counter


def check(d):
    # Distribute the two excess incidences in all ways, including equal contacts.
    masks = [1 << i for i in range(d)]
    doubles = list(map(sum, combinations(masks, 2)))
    triples = list(map(sum, combinations(masks, 3)))
    counts = Counter()
    for heavy in [(t,) for t in triples] + list(combinations_with_replacement(doubles, 2)):
        pool = list(heavy)
        for mask in masks:
            pool.extend([mask] * (3 - sum(bool(mask & x) for x in heavy)))
        assert len(pool) == 3*d - 2
        # Independently enumerate all masks for each number of rivals.
        hit = {0}
        curve = [d]
        while curve[-1] > 0:
            hit |= {s | x for s in hit for x in pool}
            curve.append(d - max(x.bit_count() for x in hit))
        tau = len(curve)-1
        e = d-tau
        top = max(x.bit_count() for x in pool)
        assert e in (1, 2)
        assert curve[1] == d-top
        assert all(x == max(0, d-e-t) for t, x in enumerate(curve) if t >= 2)
        counts[top, e] += 1
    assert set(counts) == {(2, 1), (2, 2), (3, 2)}
    # Budget one distinguishes a triple contact from two disjoint doubles.
    # The peak alone cannot distinguish the two possible tails for doubles.
    return sum(counts.values())


if __name__ == "__main__":
    print(sum(check(d) for d in range(4, 10)), "local contact patterns")
    for n in (71, 284, 1136, 4544):
        d = (n+1)//3
        assert n*d % 4 == 0
        assert [t for t in range(2, d+1) if max(0, d-1-t) != max(0, d-2-t)] == list(range(2, d-1))
        print(n, "objects, informative budgets from 2 through", d-2)
