"""Exhaustion on small partitions, then a universally covered graph family."""

from itertools import product


def partitions(n):
    def extend(prefix):
        if len(prefix) == n:
            yield prefix
        else:
            for a in range(2 + max(prefix, default=-1)):
                yield from extend(prefix + (a,))

    yield from extend(())


def check_partition():
    n = 4
    pts = range(n)
    subsets = [{i for i in pts if mask >> i & 1} for mask in range(1 << n)]
    checked = 0
    for p in partitions(n):
        for f, h in product(subsets, repeat=2):
            cols = [set(pts), f, h, {0}]
            exposed = {i for i in pts if any(i in s and
                       sum(p[j] == p[i] for j in s) == 1 for s in cols)}
            for s in cols:
                bad = {i for i in s if sum(p[j] == p[i] for j in s) == 1}
                assert len(bad) <= len(set(p))
            for i in pts:
                # The middle row imposes no conditions on the decoder.
                rows = [{i}, {0, i}, {j for j in pts if p[j] == p[i]}]
                answers = [{k for k, s in enumerate(cols) if len(s & r) == 1} for r in rows]
                exists = any(answers[0] <= yes and not answers[2] & yes for yes in subsets)
                assert exists == (i not in exposed)
                checked += 1
    print("partition and decoder checks", checked)


def path():
    # Path 0--1--2, two labels per undirected edge, all four coordinates visible.
    q = 8
    words = list(product(range(q), repeat=4))
    n = len(words)
    assert 8 * 5 < q**2
    opaque = {i for i in range(n) if (i**2 + 5*i + 3) % 17 < 3}
    cols = [set(range(n)), {0}, {i for i, y in enumerate(words) if y[:2] == (0, 0)},
            {i for i, y in enumerate(words) if y[2:] == (0, 0)}, opaque]
    answers = [set() for _ in words]
    negatives = [set() for _ in words]
    for a, b, c in product(range(2), repeat=3):
        fixed = [not (a and b)] * 2 + [not (b and c)] * 2
        parts = {}
        for i, y in enumerate(words):
            key = tuple(z for keep, z in zip(fixed, y) if keep)
            parts.setdefault(key, set()).add(i)
        assert len(parts) == q ** sum(fixed)
        for group in parts.values():
            assert len(group) == q**(4-sum(fixed))
            good = {k for k, col in enumerate(cols) if len(col & group) == 1}
            assert good
            for i in group:
                (answers if all(fixed) else negatives)[i].update(good)
    avoid = [i for i in range(n) if not answers[i] & negatives[i]]
    assert len(avoid) >= n - 5 * (2*q**2 + 1)
    for i in avoid:
        assert answers[i] == {k for k, f in enumerate(cols) if i in f}
    # A list that targets a single exposed pair for each possible value
    # already prevents decoding for every choice of the designated point.
    pair_filters = [{i for i, y in enumerate(words) if y[:2] == t}
                    for t in product(range(q), repeat=2)]
    for i, y in enumerate(words):
        f = pair_filters[y[0]*q+y[1]]
        assert i in f
        group = {j for j in range(y[2]*q+y[3], n, q*q)}
        assert group & f == {i}
    print("covered graph rows", n*8, "admissible centers", len(avoid),
          "pair filters", len(pair_filters))


if __name__ == "__main__":
    check_partition()
    path()
