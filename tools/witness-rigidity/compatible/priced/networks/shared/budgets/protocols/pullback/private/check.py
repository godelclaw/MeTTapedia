"""Minimum support of a nested region and the cost of sharing at a cut."""

from itertools import permutations, product, combinations


def minimum(k, e, f):
    # All columns outside the required ones can be deleted.
    active = {e[0], k + e[1], f[0], k + f[1]}
    rows = []
    for p in permutations(range(k)):
        match = set(enumerate(p))
        need = match & {e, f}
        if need:
            columns = {c for i, j in need for c in (i, k + j)}
            label = {c: (i, j) for i, j in match for c in (i, k + j)}
            rows.append((columns, label))
    best = k * k
    # In a specified column order the least possible row is a prefix
    # ending at the last required column of the row.
    for order in permutations(active):
        used = set()
        for needed, label in rows:
            length = 1 + max(order.index(c) for c in needed)
            used.update(label[c] for c in order[:length])
        best = min(best, len(used))
    return best


def check_support(k):
    labels = list(product(range(k), repeat=2))
    pairs = (
        list(combinations(labels, 2))
        if k <= 4
        else [((0, 0), (0, 1)), ((0, 0), (1, 0)), ((0, 0), (1, 1))]
    )
    groups = [set(), set()]
    for e, f in pairs:
        groups[int(e[0] != f[0] and e[1] != f[1])].add(minimum(k, e, f))
    assert groups == [{k + 1}, {2 * k - 2}]
    print(k, len(pairs), [next(iter(g)) for g in groups], 2 * k * k - 1 + k // 2)


def loss_cases():
    # Two private points per index. Identical regions, overlapping
    # regions and unused lines are all allowed. If two labels are
    # fully contained in one line the inequality can fail.
    labels = (3, 12)

    def full(v):
        return sum(v & t == t for t in labels)

    def potential(front):
        if not front:
            return 0
        return len(front) + sum(sum(bool(v & t) for v in front) == 1 for t in labels)

    count = excluded = 0
    for p, q in product(range(16), repeat=2):
        for shared in ((), (p,), (q,), (p, q)):
            for child in range(16):
                if child & ~(p | q):
                    continue
                for other in range(16):
                    live = shared + (other, child)
                    if child | other | sum_bits(shared) != 15:
                        continue
                    previous = (p, q, other)
                    ok = potential(previous) <= potential(live) + 1
                    if all(full(v) <= 1 for v in live + previous):
                        assert ok
                        count += 1
                    elif not ok:
                        excluded += 1
    assert excluded > 0
    print("Narrow transitions", count, "excluded failures", excluded)


def sum_bits(parts):
    mask = 0
    for v in parts:
        mask |= v
    return mask


if __name__ == "__main__":
    loss_cases()
    for k in range(3, 8):
        check_support(k)
