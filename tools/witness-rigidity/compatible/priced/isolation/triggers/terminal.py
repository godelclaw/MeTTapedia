"""Direct prefix evaluation and exhaustive terminal outputs on a path."""
from itertools import product

# Four variables, four other headers. The low bit holds the payload.
BIT, NEG, AND, OR = 8, 10, 12, 14
EDGES = 3, 6
SITES = 3, 12


def encode(x, a, d):
    eq, active, guards = [BIT + 1], [BIT], [BIT + 1]
    for j in range(4):
        lit = [2*j] if d >> j & 1 else [NEG, 2*j]
        eq = [AND] + eq + lit
    for i in range(3):
        calls = [BIT]
        for e, edge in enumerate(EDGES):
            if edge >> i & 1:
                for j in range(2*e, 2*e+2):
                    calls = [OR, 2*j if a >> j & 1 else BIT] + calls
        active = [OR] + calls + active
        guards = [AND, OR, BIT + (x >> i & 1), NEG] + calls + guards
    return [OR] + eq + [AND] + active + guards


def models(code):
    # Evaluate all assignments with one stack of truth tables.
    masks = [sum(1 << y for y in range(16) if y >> j & 1) for j in range(4)]
    stack = []
    for token in reversed(code):
        if token < BIT:
            assert token % 2 == 0
            stack.append(masks[token // 2])
        elif token in (BIT, BIT+1):
            stack.append((token & 1)*65535)
        elif token == NEG:
            stack.append(stack.pop() ^ 65535)
        elif token == AND:
            stack.append(stack.pop() & stack.pop())
        else:
            assert token == OR
            stack.append(stack.pop() | stack.pop())
    value, = stack
    return value


def conflicts(x):
    return sum(1 << i for i, edge in enumerate(EDGES) if x & edge == edge)


def check(a, d):
    words = [encode(x, a, d) for x in range(8)]
    sat = list(map(models, words))
    for x, word in enumerate(words):
        assert len(word) == len(words[0])
        assert sum((u ^ v).bit_count() for u, v in zip(word, words[0])) == x.bit_count()
        expected = 1 << d
        for y in range(16):
            selected = [edge for edge, s in zip(EDGES, SITES) if s & a & y]
            if selected and all(x & edge == edge for edge in selected):
                expected |= 1 << y
        assert sat[x] == expected
        if not conflicts(x):
            assert sat[x] == 1 << d
    hits = [sum(1 << y for y in range(16) if (a & y).bit_count() == 1 and a & y & s)
            for s in SITES]
    # Group identical tables before checking every positive input certificate.
    profiles = set()
    for f in range(65536):
        ok = sum(1 << x for x, row in enumerate(sat) if (row & f).bit_count() == 1)
        if not f >> d & 1:
            assert all(conflicts(x) for x in range(8) if ok >> x & 1)
            continue
        misses = int(not f & hits[0]) + 2*int(not f & hits[1])
        profiles.add((ok, misses))
    assert (255, 3) in profiles   # The singleton {d} succeeds on every input.
    counts = [0]*3
    for ok, misses in profiles:
        for x in range(8):
            if conflicts(x):
                if ok >> x & 1:
                    assert not conflicts(x) & ~misses
                continue
            assert ok >> x & 1
            pins = 0
            for i, edge in enumerate(EDGES):
                if misses >> i & 1:
                    zero = edge & ~x
                    assert zero
                    pins |= zero & -zero
            def safe(s):
                return all(conflicts(y) == 0 for y in range(8) if ok >> y & 1 and not s & y)
            assert not x & pins and pins.bit_count() <= misses.bit_count() and safe(pins)
            needed = min(s.bit_count() for s in range(8) if not x & s and safe(s))
            counts[needed] += 1
            if ok == 255 and x == 2:
                assert needed == 2
    return counts


if __name__ == "__main__":
    totals = [0]*3
    cases = 0
    for trits in product(range(3), repeat=4):
        a, d = (sum(1 << j for j, t in enumerate(trits) if t == k) for k in (1, 2))
        totals = [u+v for u, v in zip(totals, check(a, d))]
        cases += 1
    print("settings, formulas, filters with setting, minimum pins", cases, 8*cases,
          65536*cases, totals)
    assert all(totals)
