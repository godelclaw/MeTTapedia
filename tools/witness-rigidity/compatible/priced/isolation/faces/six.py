"""An independent packing check and completion of an optimal partition."""
from itertools import combinations


def private(block):
    for x in block:
        if not any(all((x ^ y) & (1 << i) for y in block if y != x) for i in range(6)):
            return False
    return True


def star(c):
    return {c ^ (1 << i) for i in range(6)}


def packing(centers):
    if not centers:
        return ()
    c, *rest = centers
    fit = [y for y in rest if star(y).isdisjoint(star(c))]
    left = (c,) + packing(fit)
    right = packing(rest)
    return max(left, right, key=len)


def fill(remainder):
    if not remainder:
        return []
    x = min(remainder)
    for triple in combinations(sorted(remainder - {x}), 3):
        part = set(triple) | {x}
        if private(part):
            more = fill(remainder - part)
            if more is not None:
                return [part] + more
    return None


def check():
    words = set(range(64))
    # Enumerate maximal classes from every possible vector of majority symbols.
    stars = [star(c) for c in words]
    assert len({frozenset(s) for s in stars}) == 64
    assert all(len(s) == 6 and private(s) for s in stars)
    best = [packing([x for x in words if x.bit_count() % 2 == v]) for v in [0, 1]]
    assert list(map(len, best)) == [4, 4]
    assert 8*6 + 3*5 < 64
    for a in range(1, 64, 2):
        if a.bit_count() % 2 == 0:
            continue
        fixed = [star(c ^ t) for c in best[0] for t in (0, a)]
        rest = fill(words - set.union(*fixed))
        if rest is not None:
            result = fixed + rest
            assert len(result) == 12 and all(map(private, result))
            assert set.union(*result) == words and sum(map(len, result)) == 64
            print("largest disjoint star family", sum(map(len, best)))
            print("class sizes", sorted(map(len, result)))
            return
    raise AssertionError("no completion")


if __name__ == "__main__":
    check()
