"""Two functions with the same count profile and different optimal prices."""

from collections import Counter
from itertools import combinations


def color(x):
    a = 0
    for i in range(7):
        if (x >> i) & 1:
            a ^= i + 1
    return a


def twist(a):
    b, x, y = a & 1, (a >> 1) & 1, a >> 2
    return (b | y << 1 | (x ^ y) << 2) if b else a


def compare(change):
    words = range(1 << 14)
    errors = {x for x in words if change(color(x)) == color(x >> 7)}
    f = [(x.bit_count() & 1) ^ (x in errors) for x in words]
    counts = Counter()
    partitions = set()
    for x in words:
        safe = [i for i in range(14) if f[x] == f[x ^ (1 << i)]]
        assert len(safe) == (14 if x in errors else 2)
        masks = frozenset((i, j) for i, j in combinations(safe, 2)
                          if f[x] == f[x ^ (1 << i) ^ (1 << j)])
        if x in errors:
            assert len(masks) == 7 and len(set().union(*masks)) == 14
            partitions.add(masks)
        else:
            assert len(masks) == 1
        counts.update(masks)
    # Reward omission of position zero together with at least one other.
    # No constant face has dimension above two.
    options = [(0, i) for i in range(1, 14)]

    def cylinders(pair):
        a, b = [1 << i for i in pair]
        return {x for x in words if f[x] == f[x ^ a] == f[x ^ b] == f[x ^ a ^ b]}

    paid = [cylinders(pair) for pair in options]
    assert [len(a) for a in paid] == [counts[p] for p in options]
    # Read all six other positions in the first half, then choose a partner.
    saw = {}
    for pair, words_with_pair in zip(options, paid):
        for x in words_with_pair:
            first = (x & 127) >> 1
            if first in saw:
                assert saw[first] == pair
            saw[first] = pair
    assert len(saw) == 64
    adaptive = len(set().union(*paid))
    best = max(map(len, paid))
    assert adaptive == 2 * len(errors)
    print(f"errors={len(errors)} partitions={len(partitions)} "
          f"paid masks={[len(a) for a in paid if a]} best fixed={best} "
          f"adaptive={adaptive}")
    return adaptive, best


if __name__ == "__main__":
    assert compare(lambda a: a) == (4096, 4096)
    assert compare(twist) == (4096, 1024)
