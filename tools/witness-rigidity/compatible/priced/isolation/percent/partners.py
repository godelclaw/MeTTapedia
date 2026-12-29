"""Crossed cylinders for all depth-two adaptive readers on an edge and two controls."""
from collections import defaultdict
from itertools import product

WORDS = range(16)
LEGAL = [x for x in WORDS if x & 3 != 3]
BITS = (1, 2, 4, 8)


def reads(x, tree):
    root, low, high = tree
    mask = root | (high if root & x else low)
    return mask, mask & x


def trees():
    yield (0, 0, 0)
    for root in BITS:
        children = [0] + [i for i in BITS if i != root]
        for lo, hi in product(children, repeat=2):
            yield root, lo, hi


def mix(a, b):
    # All completions, including illegal ones.
    return frozenset(x for x in WORDS if (x & a[0], x & b[0]) == (a[1], b[1]))


def selected(a, b):
    joint = mix(a, b)
    return (joint and not joint.difference(LEGAL)
            and (not (a[0] & b[0] & 3) or any(x & 3 == 0 for x in joint)))


def weight(x, k):
    return 1 if x & 3 else k


def check():
    anchors = partners = enlarged = switches = comparisons = 0
    readers = list(trees())
    for lt, rt in product(readers, repeat=2):
        groups = defaultdict(set)
        for x in LEGAL:
            groups[reads(x, lt), reads(x, rt)].add(x)
        for a, b in groups:
            if (a[0] & 3, b[0] & 3) != (1, 2) or (a[1] | b[1]) & 3:
                continue
            if not selected(a, b):
                continue
            anchors += 1
            by_image = defaultdict(list)
            for (c, d), group in groups.items():
                if not (selected(c, b) and selected(a, d) and selected(c, d)):
                    continue
                partners += 1
                assert group == mix(c, d)
                bad = bool(c[0] & 2 or d[0] & 1)
                clean = {y for y in group if not bad or not y & 3}
                if clean != group:
                    enlarged += 1
                for k in (1, 3, 179, 17900):
                    assert sum(weight(y, k) for y in clean) * (k + 1) >= (
                        sum(weight(y, k) for y in group) * k)
                for y in clean:
                    switches += (c[0], d[0]) != (a[0], b[0])
                    key = (y & ~3, bool(y & 3))
                    for z, e, f in by_image[key]:
                        comparisons += 1
                        if not (mix(c, f) | mix(e, d)).difference(LEGAL):
                            assert y == z
                    by_image[key].append((y, c, d))
    print(len(readers)**2, anchors, partners, enlarged, switches, comparisons)
    assert min(anchors, partners, enlarged, switches, comparisons) > 0


def counterexamples():
    # Selected alternative at 1101 has no clean member with its controls.
    # The larger cylinder contains 1100, which cannot be discarded.
    lt, rt = (4, 1, 2), (8, 2, 0)
    x, y = 0, 13
    selected_words = [x, 4, 8, y]
    a, b = reads(x, lt), reads(x, rt)
    c, d = reads(y, lt), reads(y, rt)
    for left, right in product((a, c), (b, d)):
        assert selected(left, right) and mix(left, right).intersection(selected_words)
    assert mix(c, d) == {12, 13}
    assert mix(c, d).intersection(selected_words) == {13}
    assert (c[0] & b[0]) == 2

    # Without the off-support condition, two fixed opposite readers admit both orientations.
    records = [(reads(i, (1, 0, 0)), reads(i, (2, 0, 0))) for i in (0, 1, 2)]
    assert 3 in mix(records[1][0], records[2][1])
    assert 3 not in LEGAL


if __name__ == "__main__":
    check()
    counterexamples()
