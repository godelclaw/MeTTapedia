"""Cross-check common orders against all two-answer selections on small sets."""

from itertools import permutations, product, combinations


def partitions(n):
    if not n:
        yield ()
        return
    for p in partitions(n - 1):
        for a in range(2 + max(p, default=-1)):
            yield p + (a,)


def order_fits(p, order):
    seq = [p[i] for i in order]
    return len(set(seq)) == 1 + sum(a != b for a, b in zip(seq, seq[1:]))


def pair_fits(p, pairs, choice):
    # Directly test agreement across *all* pairs with matching projected laws.
    seen = {}
    for (a, b), c in zip(pairs, choice):
        labels = tuple(sorted((p[a], p[b])))
        if seen.setdefault(labels, p[c]) != p[c]:
            return False
    return True


def families(n):
    ps = list(partitions(n))
    pairs = list(combinations(range(n), 2))
    orders = list(permutations(range(n)))
    choices = list(product(*pairs))

    def support(v):
        return sum(1 << j for j, x in enumerate(v) if x)

    by_order = [support(order_fits(p, o) for o in orders) for p in ps]
    by_pair = [support(pair_fits(p, pairs, c) for c in choices) for p in ps]

    def common(masks, f):
        shared = -1
        for i in f:
            shared &= masks[i]
        return bool(shared)

    counts = passed = 0
    for k in range(len(ps) + 1 if n == 4 else 4):
        for f in combinations(range(len(ps)), k):
            left = common(by_order, f)
            right = common(by_pair, f)
            assert left == right
            counts += 1
            passed += left
    print(n, "answers,", counts, "families,", passed, "with a common order")


def modules(n):
    # A module is never separated by the out-neighbourhood of an outsider.
    full = (1 << n) - 1
    pairs = list(combinations(range(n), 2))
    for k in range(1 << len(pairs)):
        beats = [0] * n
        for i, (a, b) in enumerate(pairs):
            if k >> i & 1:
                a, b = b, a
            beats[a] |= 1 << b

        def arrange(xs):
            if not xs:
                return []
            x = xs[0]
            pre = [a for a in xs[1:] if beats[a] >> x & 1]
            post = [a for a in xs[1:] if beats[x] >> a & 1]
            return arrange(pre) + [x] + arrange(post)

        order = arrange(list(range(n)))
        intervals = {
            sum(1 << x for x in order[i:j])
            for i in range(n)
            for j in range(i + 1, n + 1)
        }
        for mask in range(1, full + 1):
            if mask not in intervals:
                assert any(
                    not mask >> a & 1 and beats[a] & mask not in (0, mask)
                    for a in range(n)
                )
    print(1 << len(pairs), "tournaments on", n, "vertices")


def triangles():
    triples = list(product(range(2), repeat=3))
    assert (
        min(sum(x[i] == x[j] for i, j in combinations(range(3), 2)) for x in triples)
        == 1
    )
    good = [x for x in triples if len(set(x)) == 2]
    for i, j in combinations(range(3), 2):
        assert sum(x[i] == x[j] for x in good) == 2
        assert sum(x[i] for x in good) == 3
    assert not any(a == b == c and a != c for a, b, c in triples)
    print("Triangle controls pass")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are needed.")
    families(4)
    families(5)
    modules(6)
    triangles()
