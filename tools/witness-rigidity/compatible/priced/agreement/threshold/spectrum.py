"""Direct price checks for conditional events on all ordered three-by-three tables."""

from collections import Counter
from itertools import product

from atoms import paths, prices


def tables(w):
    guard = tuple(int(x != 0) for x in w)
    event = tuple(int(x > 0) for x in w)
    return event, guard


def profile(w, ps):
    e, c = tables(w)

    def safe(a, b):
        loss = [b * x - a * y for x, y in zip(e, c)]
        return all(prices(loss, p, 3) for p in ps)

    return tuple(int(safe(*r)) for r in [(1, 5), (2, 5), (1, 2), (4, 7), (6, 7)])


def switches(w):
    e, c = tables(w)
    seen = set()
    for i, j, k, l in product(range(3), repeat=4):
        if i >= j or k >= l:
            continue

        def change(f):
            return f[3 * i + k] + f[3 * j + l] - f[3 * j + k] - f[3 * i + l]

        seen.add((change(e), change(c)))
    return seen


def check():
    ps = list(paths(3))
    count = Counter()
    nested = 0
    for w in product((-1, 0, 1), repeat=9):
        vs = profile(w, ps)
        lo, mid, hi = vs[0], vs[2], vs[4]
        assert vs[0] == vs[1] and vs[3] == vs[4]
        changes = switches(w)
        assert lo == (mid and (1, 2) not in changes)
        assert hi == (mid and (-1, -2) not in changes)
        _, g = tables(w)
        rows = [{k for k in range(3) if g[i * 3 + k]} for i in range(3)]
        chain = all(x <= y or y <= x for x, y in product(rows, repeat=2))
        assert chain == all(abs(v) <= 1 for _, v in changes)
        if chain:
            nested += 1
            assert lo == mid == hi
        count[(lo, mid, hi)] += 1
    print("nested", nested, "out of", sum(count.values()))
    for s, n in sorted(count.items()):
        print(s, n)
    assert len(count) == 5


if __name__ == "__main__":
    check()
