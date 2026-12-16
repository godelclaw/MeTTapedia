"""Independent exact tests for nonnegative subcube representations."""
from fractions import Fraction
from functools import cache
from itertools import product

from read_once import column
from tribes import cost, lift, partition


def masks(n):
    full = (1 << (1 << n))-1
    bits = [{'*': full, '1': column(n, k), '0': full ^ column(n, k)} for k in range(n)]

    def cube(word):
        assert len(word) == n
        mask = full
        for bit, symbol in zip(bits, word):
            mask &= bit[symbol]
        return mask
    return cube


def check_partition(cube, words, target, weights=None):
    seen = count = 0
    for word in words:
        box = cube(word)
        assert not box & seen
        if weights:
            assert measure(weights, box) == 1
        seen |= box
        count += 1
    assert seen == target
    return count


def groups():
    # Verify three different parenthesizations without expanding the bits.
    count = 0
    for s in range(1, 15):
        f = masks(s)
        target = ((1 << (1 << s))-1) ^ 1
        for split in (lambda n: 1, lambda n: n//2, lambda n: n-1):
            words = partition(s, split)
            assert all(w.count('*') - w.count('-') in ((0,) if s % 2 else (-1, 1))
                       for w in words)
            count += check_partition(lambda w: f(w.replace('+', '1').replace('-', '0')),
                                     words, target)
            for m in (2, 3, 5, 23, 100):
                size = sum(m**w.count('-') for w in words)
                assert size == cost(m, s)
                if m == 2:
                    assert size == 2**s-1
    print(f"{count} group intervals checked on all group patterns through s=14.")


def dual(m, s):
    h = {0: Fraction(1), 1: Fraction(1-m)}
    for j in range(s+1):
        h[j+2] = h[j+1] + m*h[j]
        h[-j-1] = (h[1-j]-h[-j])/m
    assert max(h.values()) == 1
    offset = 1-s % 2
    rows = []
    target = 0
    for v in range(1 << (m*s)):
        missing = [m - ((v >> (m*i)) & ((1 << m)-1)).bit_count() for i in range(s)]
        if 0 in missing:
            target |= 1 << v
        rows.append(h[offset-sum(missing)] if max(missing) <= 1 else Fraction(0))
    return rows, target


def measure(weights, mask):
    result = 0
    while mask:
        low = mask & -mask
        result += weights[low.bit_length()-1]
        mask ^= low
    return result


def exact_cover(target, candidates):
    by_row = {j: [] for j in range(target.bit_length()) if target >> j & 1}
    for c in candidates:
        for j in by_row:
            if c >> j & 1:
                by_row[j].append(c)

    @cache
    def solve(rows):
        if not rows:
            return 0
        j = min((i for i in by_row if rows >> i & 1), key=lambda i: len(by_row[i]))
        return 1 + min(solve(rows ^ c) for c in by_row[j] if c & rows == c)
    return solve(target)


def physical():
    cubes = instances = opt = 0
    for m in range(2, 6):
        for s in range(1, 1 + 10//m):
            n = m*s
            f = masks(n)
            weights, target = dual(m, s)
            goal = cost(m, s)
            assert measure(weights, target) == goal
            assert check_partition(f, lift(m, partition(s)), target, weights) == goal
            candidates = []
            for w in product('01*', repeat=n):
                box = f(w)
                assert measure(weights, box) <= 1
                if box & target == box:
                    candidates.append(box)
                cubes += 1
            if n <= 6:
                assert exact_cover(target, candidates) == goal
                opt += 1
            instances += 1
    print(f"{cubes} physical boxes checked across {instances} instances, "
          f"{opt} direct minimum partition searches.")


if __name__ == '__main__':
    groups()
    physical()
