"""Direct joint counts for binary cuts and an adversarial mixed-size family."""
from itertools import product


def affine(n):
    return [sum((b ^ ((y & a).bit_count() & 1)) << y for y in range(1 << n))
            for a in range(1 << n) for b in (0, 1)]


def cuts():
    bits = affine(3)
    # Each zero set is the fiber of 00 under a uniform two-bit affine map.
    zero = [u & v for u, v in product(bits, repeat=2)]
    miss = [sum(not (s & z) for z in zero) for s in range(256)]
    denom = len(bits) ** 2 * len(zero) ** 4
    for s in range(256):
        fail = scarce = 0
        for a, b in product(bits, repeat=2):
            cells = (s & a & b, s & a & ~b, s & ~a & b, s & ~a & ~b)
            sizes = [c.bit_count() for c in cells]
            rare = sum(8 * x >= s.bit_count() for x in sizes) < 2
            if rare:
                scarce += 1
                assert all(4 * min((s & u).bit_count(), (s & ~u).bit_count())
                           < s.bit_count() for u in (a, b))
            fail += miss[cells[0]] * miss[cells[1]] * miss[cells[2]] * miss[cells[3]]
        assert scarce * s.bit_count() ** 2 <= 256 * len(bits) ** 2
        assert fail * s.bit_count() ** 2 <= 512 * 2 ** 2 * denom
    return 256 * len(bits) ** 2, denom


def mixed():
    # Two split bits, then an affine map on the next two bits in each cell.
    def raw(y):
        return (y >> 2 & 3) ^ (0, 1, 3, 2)[y & 3]

    m = 1 << 17
    palette = range(4)
    d = 0
    f = [{0, 1, 2}, set(range(15)),
         {y for y in range(m) if raw(y) != 0} | {d},
         {y for y in range(m) if raw(y) != 1}]
    assert all(d in col for col in f)
    assert sum(2 / len(col) for col in f) < 1
    small = [col for col in f if len(col) <= 32768 * 2]
    assert len(small) == 2
    reps = [{2, 3}, {1, 4}]
    pool = set.union(*reps)
    rest = [col - pool - {d} for col in f if col not in small]
    surviving = [a for a in palette if all(any(raw(y) == a for y in col) for col in rest)]
    assert surviving == [2, 3]
    drops = [{y for y in pool if raw(y) == a} for a in surviving]

    def names(y, correct):
        return [i for i, a in enumerate(surviving)
                if y in reps[i] or (raw(y) == a and (not correct or y not in drops[i]))]

    assert all(len(names(y, True)) <= 1 for y in range(m))
    assert all(any(i in names(y, True) for y in col - {d}) for col in f for i in range(2))
    broken = [y for y in pool if len(names(y, False)) > 1]
    assert broken == [2]
    return list(map(len, rest)), sorted(broken)


if __name__ == "__main__":
    print("subset and split pairs, combined seeds per subset", cuts())
    print("residual sizes and collisions without exclusions", mixed())
