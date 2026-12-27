"""Direct controls on every binary tensor with four binary inputs."""

from itertools import product, combinations


def outer(m):
    return {
        sum(1 << x for x in range(1 << m) if x & mask == value)
        for mask in range(1 << m)
        for value in range(1 << m)
        if value & mask == value
    }


def span(columns):
    v = {0}
    for c in columns:
        v |= {w ^ c for w in v}
    return v


def fourth():
    pure = outer(4)
    assert len(pure) == 81
    tensors = {0}
    rank = [0] * 65536
    for r in range(1, 17):
        new = {a ^ b for a in tensors for b in pure} - tensors
        for x in new:
            rank[x] = r
        tensors |= new
        if len(tensors) == 65536:
            break
    assert len(tensors) == 65536
    print("Maximum binary rank", max(rank))
    small = outer(2)
    assert len(small) == 9
    good = tight = broken = 0
    for x in range(1, 65536):
        cols = [(x >> (4 * j)) & 15 for j in range(4)]
        rows = [sum(((c >> j) & 1) << i for i, c in enumerate(cols)) for j in range(4)]
        left = span(cols)
        right = span(rows)
        assert len(left) == len(right)
        w = len(left).bit_length() - 1
        bound = w + int(not left & small) + int(not right & small)
        assert bound <= rank[x]
        if bound > w:
            good += 1
            tight += bound == rank[x]
        if w + 2 > rank[x]:
            broken += 1
    print(
        "65535 nonzero tensors, cut improvements",
        good,
        "tight",
        tight,
        "overclaims without exclusions",
        broken,
    )
    # A constant, viewed as one four-factor product.
    assert rank[65535] == 1


def coordinates():
    spaces = {
        frozenset(span(s)) for j in range(4) for s in combinations(range(1, 8), j)
    }
    assert len(spaces) == 16
    local = common = 0
    for a, b in product(spaces, repeat=2):
        d = [m for m in range(8) if all(m & x in b for x in a)]
        used = sum(i for i in [1, 2, 4] if any(i & x for x in a))
        if all(any(m & i for m in d) for i in [1, 2, 4] if i & used):
            local += 1
            assert len(a) <= len(b)
            if used in d:
                common += 1
    assert local > common
    print(
        "256 space pairs, local masks", local, "one mask on active coordinates", common
    )
    # Binary matrix pencil with no rank-one point until the field is extended.
    assert span([9, 14]).isdisjoint(outer(2))


if __name__ == "__main__":
    coordinates()
    fourth()
