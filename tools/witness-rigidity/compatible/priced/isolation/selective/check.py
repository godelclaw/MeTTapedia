"""Direct checks of parity packing, local prices and flat Boolean formulas."""
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb
from random import Random


def inequalities(m, q, cols):
    little = [c for c in cols if c.bit_count() <= q]
    big = [c for c in cols if c.bit_count() > q]
    bins = {}
    seen = False
    for i in range(m):
        x = 1 << i
        sig = tuple(j for j, c in enumerate(little) if x & c)
        if not sig:
            if sum(Fraction(q, c.bit_count()) for c in big if c & x) < Fraction(6, 5):
                seen = True
        if len(sig) <= 1:
            bins.setdefault(sig, []).append(x)
    pairs = [x | y for s in bins.values() for x, y in zip(s[::2], s[1::2])]
    assert 2*m <= 4*len(pairs) + (2+q)*len(little) + 2
    if not seen:
        assert 6*m + q*len(big) <= 6*q*len(cols)
    # Check every subfamily of pairs, including the empty subfamily.
    a = min((z.bit_count() for z in range(1, 1 << m)
             if all((z & c).bit_count() != 1 for c in cols)), default=m+1)-1
    patterns = set()
    for z in range(1 << len(pairs)):
        if 4*z.bit_count() > a:
            continue
        union = sum(p for j, p in enumerate(pairs) if z >> j & 1)
        assert all((union & c).bit_count() % 2 == 0 for c in little)
        code = tuple((union & c).bit_count() % 2 for c in big)
        assert code not in patterns
        patterns.add(code)
    assert len(patterns) == sum(comb(len(pairs), i) for i in range(a//4 + 1))
    return len(patterns) > 1, not seen


def lists():
    total = nontrivial = blocked = 0

    def check(m, q, cols):
        nonlocal total, nontrivial, blocked
        used, failed = inequalities(m, q, cols)
        total += 1
        nontrivial += used
        blocked += failed

    for m, k in [(3, 5), (4, 4), (5, 3)]:
        for cols in combinations_with_replacement(range(1 << m), k):
            for q in range(1, m):
                check(m, q, cols)
    rng = Random(2471)
    for m in range(5, 11):
        for _ in range(240):
            cols = [rng.randrange(1 << m) for _ in range(m+7)]
            check(m, 2, cols)
    # Pair selectivity alone does not force distinct pair signatures.
    cols = (3, 12, 5, 10)
    assert len({tuple((c >> i) & 1 for c in cols) for i in range(4)}) == 4
    assert all((3 & c).bit_count() % 2 == (12 & c).bit_count() % 2 for c in cols)
    assert nontrivial and blocked
    return total, nontrivial, blocked


def encode(n, rows, guard=True):
    # Variables are nonnegative addresses. Five negative opcodes are disjoint.
    word = []
    reps = {}
    for i in range(n):
        col = tuple((x >> i) & 1 for x in rows)
        j = reps.setdefault(col, i)
        if guard:
            word.extend([-1, -2, -1, i, j, -1, -3, i, -3, j])
    for x in rows:
        word.append(-2)
        for i in reps.values():
            word.append(-1)
            if not (x >> i & 1):
                word.append(-3)
            word.append(i)
        word.append(-4)
    word.append(-5)
    return word


def parse(word, x):
    s = []
    for c in reversed(word):
        if c >= 0:
            s.append((x >> c) & 1)
        elif c == -1:
            s.append(s.pop() & s.pop())
        elif c == -2:
            s.append(s.pop() | s.pop())
        elif c == -3:
            s.append(1-s.pop())
        else:
            assert c in {-4, -5}
            s.append(c == -4)
    assert len(s) == 1
    return s.pop()


def groups():
    # An unguarded projection spuriously accepts 10 if only 00 is prescribed.
    assert parse(encode(2, [0], False), 2)
    assert not parse(encode(2, [0]), 2)
    checked = 0
    for n in range(1, 5):
        for mask, h in product(range(1 << min(9, 1 << n)), (1, 2, 4)):
            rows = [i for i in range(1 << n) if mask >> i & 1]
            word = []
            for j in range(0, len(rows), h):
                word.append(-2)
                word.extend(encode(n, rows[j:j+h]))
            word.append(-5)
            t = (len(rows)+h-1)//h
            assert len(word) <= 1 + t*(4+10*n+h*(2+3*2**h))
            for x in range(1 << n):
                assert bool(parse(word, x)) == (x in rows)
                checked += 1
    return checked


def parameters():
    checks = 0
    for n in range(12, 257):
        m = 1 << n
        h = (n.bit_length()-1)//2
        t = 1 << (n//3)
        b = 1 + 19*n*t
        u = t*h//4
        r = n-(16*u-1).bit_length()
        assert 4*u <= t*h and 16*u*(1 << r) <= m and h*2**h <= n
        assert 1+t*(4+10*n+h*(2+3*2**h)) <= b
        q = 1 << (n//3)
        k = m//q + (r*u-1)//6
        if k*q > m:
            assert 2*k*q <= 3*m and 6*k*q < 6*m+r*u*q <= 6*(k+1)*q
            checks += 1
    return checks


if __name__ == "__main__":
    print(lists(), "lists, nontrivial packings, local failures")
    print(groups(), "formula evaluations,", parameters(), "strict extensions")
