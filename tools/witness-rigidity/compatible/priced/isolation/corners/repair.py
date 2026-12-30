"""Check the completion rule by enumerating true assignments on the reserve."""
from collections import Counter
from itertools import product


def options(required):
    rows = Counter()
    for a, b, left, right, x, p, q, y in product(range(2), repeat=8):
        if (a and q != x) or (b and p != x):
            continue
        if (left and y != p) or (right and y != q):
            continue
        if required and not ((a or b) and (left or b) and (a or right)):
            continue
        reply = x if a and b and not left and not right else y
        rows[x, p, q, reply, y] += 1
        if required:
            assert x + reply == p + q
    return rows


def tally(v, x, m):
    return sum(a*b for a, b in zip(v, x, strict=True)) % m


def completions(m, reserve, v):
    available = [tally(reserve, z, m) for z in product(range(2), repeat=len(reserve))]
    forms = set(available)
    forced = [{(a+b) % m for b in forms} != forms for a in v]
    trials = repairs = shared = 0
    for parts in product(*(list(options_table[flag].items()) for flag in forced)):
        rows, costs = zip(*parts)
        x, p, q, reply, y = zip(*rows)
        a = tally(v, x, m)
        if any(tally(v, z, m) != a for z in (p, q)):
            continue
        b = tally(v, reply, m)
        ways = 1
        for c in costs:
            ways *= c
        for u in available:
            assert any((b+w) % m == (a+u) % m for w in available)
            trials += ways
            if a != b:
                repairs += ways
            if tally(v, y, m) != b:
                shared += ways
    return trials, repairs, shared


def boundary():
    # One edge, odd parity. Two blocks read nothing. S is the first bit.
    legal = lambda x: x != 3
    inside = lambda x: x in (1, 2)
    assert all(legal(x) for x in range(4) if inside(x))
    anchor, other = 1, 3
    assert (anchor ^ other) & 1 == 0 and not legal(other)
    assert (anchor ^ other) & 3 != 0
    # The two blocks use separate flags and query the low bit iff their
    # flag is zero. On the cell x[0]=0, all passes are legal on edge 0--1.
    def reads(x, flag):
        return flag | int(not (x & flag))
    x, p, q, y = 2, 6, 10, 15
    assert all(t & 1 == 0 for t in (x, p, q))
    assert not (x ^ p) & reads(x, 8) and not (x ^ q) & reads(x, 4)
    assert not (p ^ y) & reads(p, 4) and not (q ^ y) & reads(q, 8)
    assert reads(x, 4) & reads(x, 8) == 1
    assert y & 3 == 3 and (y ^ 1) & 3 != 3


if __name__ == "__main__":
    options_table = [options(False), options(True)]
    print("local patterns", *[sum(t.values()) for t in options_table])
    boundary()
    tables = [(2, (), (1, 1, 1)), (2, (1,), (1, 1, 1)), (3, (1,), (1, 2, 1)),
              (3, (1, 1), (2, 2, 1)), (4, (2,), (1, 2, 3)),
              (6, (3, 1), (3, 2, 1)), (6, (2, 2), (1, 3, 2))]
    counts = [completions(*t) for t in tables]
    print("trials, changed reserve needed, shared-bit correction changes sum",
          *map(sum, zip(*counts)))
    assert all(sum(col) > 0 for col in zip(*counts))
