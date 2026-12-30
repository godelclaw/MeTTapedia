"""Cross-check mixed-depth pooling without using the coding proof."""
from functools import lru_cache
from itertools import product


@lru_cache(None)
def trees(bits):
    # Every pattern of terminal supports. The rows are in binary order.
    result = {(0,)*8}
    for b in (1, 2, 4):
        if b & bits:
            children = trees(bits ^ b)
            for low, high in product(children, repeat=2):
                result.add(tuple(b | (high if x & b else low)[x] for x in range(8)))
    return result


def detected(s, pairs):
    return sum(1 << d for d in pairs if d & s)


def lengths(pairs):
    seen = [detected(s, pairs) for s in range(8)]
    rank = [0]
    for s in range(1, 8):
        rank.append(max(rank[s ^ b] + (seen[s] != seen[s ^ b])
                        for b in (1, 2, 4) if s & b))
    return seen, rank


def test(legal, bad):
    cross = {x ^ y for x in legal for y in bad}
    routed = cross | {x ^ y for x in legal for y in legal}
    seen, rank = lengths(routed)
    certify = [detected(s, cross) for s in range(8)]
    core = [min(u.bit_count() for u in range(8)
                if u & s == u and certify[u] == certify[s]) for s in range(8)]
    assert all(core[s] <= rank[s] <= s.bit_count() for s in range(8))
    # A path is eligible when no forbidden word has its transcript.
    okay = {x: [all((x ^ z) & s for z in bad) for s in range(8)] for x in legal}
    possible = {frozenset(t[x] for x in legal if okay[x][t[x]]) for t in trees(7)}
    count = tight = saved = 0
    for family in possible:
        if not family:
            continue
        count += 1
        maximal = {}
        for s in family:
            if all(seen[s] == seen[u] or seen[s] & ~seen[u] for u in family):
                maximal[seen[s]] = s
        assert all(any(seen[s] & ~m == 0 for m in maximal) for s in family)
        assert all(any(certify[s] & ~certify[t] == 0 for t in maximal.values())
                   for s in family)
        fee = sum(8 >> max(rank[s]-1, 0) for s in maximal.values())
        assert fee <= 8
        tight += fee == 8
        for c in (0, 1, 4):
            records = sum(2**(c*core[t]) for t in maximal.values())
            ceiling = max(c*core[t] + max(rank[t]-1, 0) for t in family)
            assert records <= 2**ceiling
        saved += len(maximal) < len(family)
    return count, tight, saved


def main():
    count = tight = saved = 0
    for rows in product(range(3), repeat=8):
        p = {i for i in range(8) if rows[i] == 1}
        n = {i for i in range(8) if rows[i] == 2}
        if p and n:
            a, b, c = test(p, n)
            count += a
            tight += b
            saved += c
    print(len(trees(7)), "support maps on the full cube")
    print(count, "nonempty pooled families,", tight, "tight,", saved, "shrank")

    # Sharp rank-two case on the full cube. Route on bit 0, then choose
    # one of the other bits, stopping at distinct incomparable supports.
    rank = lengths(set(range(8)))[1]
    assert sum(8 >> (rank[s]-1) for s in [3, 5]) == 8

    # Without pooling, even comparable terminal supports can overspend.
    assert sum(8 >> (rank[s]-1) for s in [1, 3]) > 8

    # The closure can be nonlinear. On these four rows, three tests are
    # needed in the best order, though two suffice at the end.
    assert lengths({x ^ y for x in (0, 1, 2, 7) for y in (0, 1, 2, 7)})[1][7] == 3


if __name__ == "__main__":
    main()
