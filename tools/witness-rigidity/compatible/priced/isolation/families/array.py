"""Direct monotone masks versus binary observations, including noncanonical terms."""
from functools import lru_cache
from itertools import combinations
from math import comb


def words(n, k):
    for sites in combinations(range(n), k):
        yield sum(1 << x for x in sites)


def minimum(rows, target):
    """Minimum cover, branching on the most constrained uncovered observation."""
    choices = []
    while target:
        bit = target & -target
        choices.append([r for r in rows if r & bit])
        target ^= bit
    choices.sort(key=len)
    assert choices[0]
    masks = [sum(1 << i for i, group in enumerate(choices) if r in group) for r in rows]
    lookup = dict(zip(rows, masks))

    @lru_cache(None)
    def cost(remaining):
        if not remaining:
            return 0
        j = (remaining & -remaining).bit_length() - 1
        return 1 + min(cost(remaining & ~lookup[r]) for r in choices[j])

    return cost((1 << len(choices)) - 1)


def verify(n, b, c):
    width = n + b * (c + 1)
    sites = n * (c + 3)
    core = (1 << n) - 1
    pads = [((1 << (c + 2)) - 1) << (n + i * (c + 2)) for i in range(n)]
    tests = [z for j in range(b + 1) for z in words(sites, j)]
    canonical = [core ^ s | sum(p for i, p in enumerate(pads) if s >> i & 1)
                 for s in range(core + 1)]
    family = [canonical[s] for s in words(n, b)]
    assert all(t.bit_count() == width for t in family)
    good = [z for z in tests if any(not t & z for t in family)]
    bad = [z for z in tests if z not in good]
    specs = [(z & core, sum(1 << i for i, p in enumerate(pads) if z & p)) for z in tests]
    assert [z for z, (x, y) in zip(tests, specs) if not x & y] == good
    rows = [sum(1 << j for j, (x, y) in enumerate(specs) if x & s == x and not y & s)
            for s in range(core + 1)]
    for s, t in enumerate(canonical):
        assert t.bit_count() == n + s.bit_count() * (c + 1)
        assert rows[s] == sum(1 << j for j, z in enumerate(tests) if not t & z)
    legal = 0
    for t in range(1 << sites):
        valid = all(t & z for z in bad)
        normal = canonical[core & ~t]
        assert valid == (normal & t == normal)
        if valid:
            legal += 1
    target = sum(1 << j for j, (x, y) in enumerate(specs) if not x & y)
    costs = []
    if b == 3:
        # Six columns. Restrict on either value of the last column to
        # get two disjoint strength-two arrays on five columns.
        assert n == 6 and c == 0
        projected = [sum(1 << j for j, (x, y) in enumerate(specs)
                         if (x | y) < 32 and (x | y).bit_count() <= 2 and
                         x & s == x and not y & s) for s in range(32)]
        need = sum(1 << j for j, (x, y) in enumerate(specs) if (x | y) < 32
                   and not x & y and (x | y).bit_count() <= 2)
        assert minimum(projected, need) == 6
        # Ten triples of a 2-(6,3,2) design, plus the two constant rows.
        selected = [0, 63]
        for i in range(5):
            selected.append(32 | 1 << i | 1 << ((i + 1) % 5))
            selected.append(31 ^ 1 << i ^ 1 << ((i + 2) % 5))
        union = 0
        for s in selected:
            union |= rows[s]
        assert union == target and len(selected) == 12
        print(n, b, c, legal, "legal terms", comb(n, b), 12, "endpoint optima")
        return 1 << sites
    for w in range(b, n + 1):
        pool = [r for s, r in enumerate(rows) if s.bit_count() <= w]
        opt = minimum(pool, target)
        assert opt * comb(w, b) >= comb(n, b)
        costs.append(opt)
    assert costs[0] == comb(n, b)
    print(n, b, c, legal, "legal terms", costs, "optima")
    return 1 << sites


def main():
    count = sum(verify(n, b, c) for n, b, c in
                [(4, 2, 0), (4, 2, 1), (5, 2, 0), (6, 2, 0), (6, 3, 0)])
    print(count, "terms checked")


if __name__ == "__main__":
    main()
