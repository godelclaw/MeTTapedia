"""Direct tests of the local completion hypothesis on a single edge."""
from itertools import product


def readers(n):
    yield [0]*(1 << n)
    for i in range(n):
        sites = [0] + [1 << j for j in range(n) if j != i]
        for pair in product(sites, repeat=2):
            yield [(1 << i) | pair[x >> i & 1] for x in range(1 << n)]


def transcript(mask, x):
    return mask, mask & x


def fits(z, t):
    return z & t[0] == t[1]


def incompatible(a, b):
    # Is there a completion setting both low bits?
    return any(fits(z, a) and fits(z, b) for z in (3, 7))


def check(left, right, words):
    pairs = {x: (transcript(left[x], x), transcript(right[x], x)) for x in words}
    support = set(pairs.values())
    if any(incompatible(a, b) for a, b in support):
        return 0, 0, 0, 0, 0
    global_ok = all(not incompatible(a, b) for a, _ in support for _, b in support)
    local_ok = True
    corners = 0
    for a, b in support:
        def opposite(c, d):
            return (a, d) in support and (c, b) in support
        near = {(c, d) for c, d in support if opposite(c, d)}
        total = sum(x+1 for x, (c, d) in pairs.items() if opposite(c, d))
        after = sum(x+1 for x, (c, d) in pairs.items()
                    if (c, d) in near and (a, d) in near and (c, b) in near)
        assert total == after
        if a[0] & b[0] & 3:
            continue
        direct = {(c, d) for c, e in support if e == b for f, d in support if f == a}
        local = {(c, d) for c, _ in near for _, d in near}
        assert direct == local
        corners += sum(c != a and d != b for c, d in local)
        local_ok &= all(not incompatible(c, d) for c, d in direct)
    assert not global_ok or local_ok
    return 1, int(local_ok), int(global_ok), int(local_ok and not global_ok and corners > 0), corners


if __name__ == "__main__":
    legal = [0, 1, 2, 4, 5, 6]
    families = [[x for j, x in enumerate(legal) if mask >> j & 1] for mask in range(1, 64)]
    rows = [check(a, b, words) for a, b in product(readers(3), repeat=2) for words in families]
    print("trials, one history, local, global, strict with a corner, nontrivial corners",
          len(rows), *map(sum, zip(*rows)))
    # Omitting the anchor leaves the two private endpoint observations unrelated.
    assert check([1]*8, [2]*8, [1, 2])[:3] == (1, 1, 0)
    assert check([1]*8, [2]*8, [0, 1, 2])[:3] == (1, 0, 0)
