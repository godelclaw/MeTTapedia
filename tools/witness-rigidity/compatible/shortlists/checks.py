"""Minimax over every subcube, query and permissible output shortlist."""
from functools import cache


def experiment(blocks, width):
    m = blocks * width
    n = m + 1
    names = (1 << m) - 1
    groups = [((1 << width) - 1) << (j * width) for j in range(blocks)]
    inputs = 1 << n
    by_size = sorted(range(1 << m), key=int.bit_count)
    acceptable = []
    contrast = 0
    count = m
    for x in range(inputs):
        c = x >> m
        full = sum(g for g in groups if x & g == g)
        ok = full | ((names ^ (x & names)) if c else 0)
        verified = 0
        for w in range(m):
            b = 1 << w
            if x & b:
                rest = groups[w // width] ^ b
                success = x & rest == rest
                reads = 1 + rest.bit_count()
            else:
                success = c
                reads = 2
            assert reads <= width
            if success:
                verified |= b
        assert ok == verified and bool(ok) == bool(c or full)
        if ok:
            contrast += (-1)**x.bit_count()
            count = min(count, ok.bit_count())
        acceptable.append(sum(1 << i for i, t in enumerate(by_size) if not ok or t & ok))
    assert abs(contrast) == 1 and count == min(width, blocks)

    # For each possible panel, record the worst minimum list size
    # over all observations on that panel.
    required = [0] * inputs

    def minimum(allowed):
        return by_size[(allowed & -allowed).bit_length() - 1].bit_count()

    @cache
    def tree(mask, value):
        if not mask:
            required[0] = max(required[0], minimum(acceptable[value]))
            return acceptable[value], (0,) * m
        best = [n] * m
        for i in range(n):
            bit = 1 << i
            if not bit & mask:
                continue
            left, a = tree(mask ^ bit, value)
            right, b = tree(mask ^ bit, value | bit)
            allowed = left & right
            for k, (p, q) in enumerate(zip(a, b)):
                best[k] = min(best[k], 1 + max(p, q))
        smallest = minimum(allowed)
        required[mask] = max(required[mask], smallest)
        for k in range(max(0, smallest - 1), m):
            best[k] = 0
        return allowed, tuple(best)

    _, costs = tree(inputs - 1, 0)
    assert tree.cache_info().currsize == 3**n
    for k, cost in enumerate(costs, 1):
        want = 0 if k >= blocks + width - 1 else max(1, n - k * width, 1 + width - k)
        assert cost == want
    for mask, actual in enumerate(required):
        # mask lists the UNREAD bits. Compare the semantic optimum
        # with the two conditions proved in Lean.
        unread = [g & mask for g in groups]
        def spans(t):
            return all(not a or t & g for g, a in zip(groups, unread))

        def backup(t):
            return any(t & g and not a & ~t for g, a in zip(groups, unread))

        def least(pred):
            return next(t.bit_count() for t in by_size if pred(t))

        if mask >> m:
            want = least(lambda t: spans(t) and backup(t))
        else:
            want = max(least(spans), least(backup))
        assert want == actual
    print(blocks, width, n, tree.cache_info().currsize, list(costs))
    tree.cache_clear()


if __name__ == "__main__":
    for dims in [(2, 2), (3, 2), (2, 3), (4, 2), (2, 4), (3, 3), (2, 5)]:
        experiment(*dims)
