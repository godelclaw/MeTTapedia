"""Direct enumeration of both optima. No priority order is used to find the weights."""

from itertools import product, combinations_with_replacement

X = range(4)
ALL = 15
IDEALS = (1, 3, 5, 15)


def compatible(r):
    # Bit i indicates that the resource is used by outcome i.
    for x, y in product(X, repeat=2):
        if not (r & (1 << x) or r & (1 << y)):
            if r & ((1 << (x | y)) | (1 << (x & y))):
                return False
    # Only [0,3] has a strict intermediate outcome.
    return (r & 9) != 9 or r == 15


def mask_sum(mask, w):
    return sum(a for i, a in enumerate(w) if mask >> i & 1)


def diamond():
    masks = [r for r in range(16) if compatible(r)]
    weights = {
        w: tuple(mask_sum(m, w) for m in IDEALS) for w in product(range(3), repeat=4)
    }
    totals = {m: {w: mask_sum(m, w) for w in weights} for m in masks}
    count = steps = 0
    for res in combinations_with_replacement(masks, 3):
        if res[0] | res[1] | res[2] != ALL:
            continue
        covers = []
        for q in range(8):
            mask = 0
            for i, resource in enumerate(res):
                if q >> i & 1:
                    mask |= resource
            covers.append((q, mask))
        loads = [(w, tuple(totals[m][w] for m in res)) for w in weights]
        opt = {}
        for b in product(range(3), repeat=3):
            allowed = [w for w, s in loads if all(x <= y for x, y in zip(s, b))]
            profile = tuple(max(weights[w][i] for w in allowed) for i in X)
            dual = tuple(
                min(mask_sum(q, b) for q, r in covers if r & m == m) for m in IDEALS
            )
            assert profile == dual
            (w,) = [w for w in allowed if weights[w] == profile]
            assert not (w[1] and w[2])
            for i, x in enumerate(b):
                if x:
                    other = b[:i] + (x - 1,) + b[i + 1 :]
                    u = opt[other]
                    assert all(abs(a - c) <= 1 for a, c in zip(w, u))
                    assert all(0 <= a - c <= 1 for a, c in zip(profile, weights[u]))
                    steps += 1
            opt[b] = w
            count += 1
    # Two binary coordinates with both levels of each having capacity one.
    # The lower set missing the join is maximized only by the two middle outcomes.
    feasible = [w for w in weights if all(totals[r][w] <= 1 for r in (3, 12, 5, 10))]
    assert max(mask_sum(7, w) for w in feasible) == 2
    assert max(mask_sum(7, w) for w in feasible if w[0] == 1) == 1
    # Drop consecutivity on a chain of three outcomes. All pairs overlap,
    # no common resource, fractional optimum 3/2 and cover price 2.
    tri = (3, 5, 6)
    assert (
        max(
            sum(w)
            for w in product(range(3), repeat=3)
            if all(mask_sum(q, w) <= 2 for q in tri)
        )
        == 3
    )
    assert min(q.bit_count() for q in range(8) if all(q & m for m in tri)) == 2
    print(len(masks), "resource patterns,", count, "tables,", steps, "unit changes")


def path():
    for n in range(1, 14):
        legal = [
            w
            for w in product(range(2), repeat=n)
            if not any(a * b for a, b in zip(w, w[1:]))
        ]
        maxima = []
        for r in (0, 1):
            candidates = [w for w in legal if w[0] <= r]
            upper = [max(sum(v[:j]) for v in candidates) for j in range(1, n + 1)]
            (w,) = [
                w
                for w in candidates
                if all(sum(w[:j]) == u for j, u in enumerate(upper, 1))
            ]
            maxima.append(w)
        assert all(a != b for a, b in zip(*maxima))
    print("All atoms change on paths of lengths 1 through 13")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are needed.")
    diamond()
    path()
