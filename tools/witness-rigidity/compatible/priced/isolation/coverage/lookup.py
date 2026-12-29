"""Direct two-stage label counts, resampling, and the shared-seed control."""
from collections import Counter
from itertools import product


def affinity(w, x):
    return ((w >> 3) + (w & x).bit_count()) % 2


def build(p, u, v):
    return sum(1 << x for x in range(8)
               if affinity((u, v)[affinity(p, x)], x))


def verify():
    universe = 255
    words = Counter(build(p, u, v) for p, u, v in product(range(16), repeat=3))
    assert sum(words.values()) == 4096
    # Compare joint enumeration against independent cell counts for every
    # first seed, subset and target label.
    tests = 0
    for p in range(16):
        maps = Counter(build(p, u, v) for u, v in product(range(16), repeat=2))
        left = [x for x in range(8) if not affinity(p, x)]
        right = [x for x in range(8) if x not in left]
        for s, a in product(range(256), range(2)):
            def avoid(cell):
                return sum(all(affinity(u, x) != a for x in cell if (1 << x) & s)
                           for u in range(16))
            direct = sum(n for m, n in maps.items()
                         if s & (m if a else universe ^ m) == 0)
            assert direct == avoid(left)*avoid(right)
            tests += 1
    # Recompute the deletion loss via full subsets and smaller test sets.
    losses = 0
    for s in range(256):
        points = [1 << x for x in range(8) if (1 << x) & s]
        direct = sum(n*(len(points) if s & m in (0, s) else
                        int((s & m).bit_count() == 1) + int((s & ~m).bit_count() == 1))
                     for m, n in words.items())
        expanded = sum(n for d in points for m, n in words.items()
                       if (s ^ d) & m in (0, s ^ d))
        assert expanded == direct
        losses += direct
    # In the sharp square array every map misses one name globally.
    # After partitioning, if every cell uses that SAME map this remains
    # true regardless of the choice of partition.
    q = 4096
    square = (q-1)**2
    t = q.bit_length()-1
    h = 1 << (2*t-1).bit_length()
    cap = 8*h + 4*h*(q-1) + 1
    assert 2*t <= h < 4*t
    assert cap <= 24*t*q < square
    assert 31*cap < square
    return len(words), tests, losses, cap, square


if __name__ == "__main__":
    print(verify())
