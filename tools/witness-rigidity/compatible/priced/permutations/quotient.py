"""An exclusion certificate for four-letter edge labels. Python 3.10+."""

from itertools import permutations, product

# Template, orbit size, matching of even words to odd words, family size,
# number of quotient partitions tried and switches surviving (bit i for switch i).
DATA = """2480 12 8324619ba570 42 0 0000000000000000
2480 4 a658291b4730 42 0 0000000000000000
2480 3 852a14b07963 164 588 c1514500fc6048a8
2480 6 582a70b41936 356 0 0000000000000000
24a0 16 8324619ba570 42 0 0000000000000000
24a0 4 867b9a120453 356 0 0000000000000000
24a0 2 862b4a170953 454 4800 ffff18ffff8850c0
6ac0 32 0a6487b25139 42 24 0000000000000000
6ac0 12 354021a9b768 356 1328 0000000000000000"""

P = list(permutations(range(4)))
U = 65535
FULL = (1 << 65536) - 1
G = [
    tuple(4 * j + i if t else 4 * i + j for i in p for j in q)
    for p, q, t in product(P, P, range(2))
]


def parity(p):
    return sum(a > b for i, a in enumerate(p) for b in p[i + 1 :]) % 2


def move(x, g):
    return sum((x >> k & 1) << i for i, k in enumerate(g))


E, O = [
    [sum(1 << (4 * i + j) for i, j in enumerate(p)) for p in P if parity(p) == d]
    for d in (0, 1)
]


def switch(i):
    return sum(15 << (4 * k + 4) for k in range(3) if i >> k & 1) ^ sum(
        0x2222 << k for k in range(3) if i >> (k + 3) & 1
    )


def bits(s):
    while s:
        x = s & -s
        yield x.bit_length() - 1
        s -= x


# Bit i represents the entire sixteen-cell binary mask i.
def equalities():
    cell = [FULL // ((1 << (1 << k)) + 1) << (1 << k) for k in range(16)]

    def counts(t):
        v = [FULL]
        for k in bits(t):
            w = cell[k]
            v = [(a & ~w) | (b & w) for a, b in zip(v + [0], [0] + v)]
        return v

    v = {p: counts(p) for p in E + O}
    return {(p, q): sum(a & b for a, b in zip(v[p], v[q])) for p in E for q in O}


def cover(s, eq, families):
    # A branch covered by a certified family needs no further pairings.
    need = set(
        FULL ^ eq[p, q]
        for p in E
        for q in O
        if (p ^ q).bit_count() == 4 and ((p ^ q) & s).bit_count() % 2
    )
    assert all(all(x & b for b in need) for x in families)
    assert all(x == y or x & ~y for x in families for y in families)

    def visit(x, even, odd):
        if any(x & y == x for y in families):
            return
        assert even, "uncovered pairing"
        best = None
        for p in even:
            choices = []
            for q in odd:
                y = x & eq[p, q]
                if all(y & b for b in need):
                    choices.append((q, y))
                    if best and len(choices) >= len(best[1]):
                        break
            if not choices:
                return
            if not best or len(choices) < len(best[1]):
                best = p, choices
                if len(choices) == 1:
                    break
        p, choices = best
        for q, y in choices:
            visit(y, even - {p}, odd - {q})

    visit(FULL, set(E), set(O))


def quotient(f, signs):
    allowed = {a ^ b for a in f for b in f}
    span = {0}
    for x in f:
        span |= {t ^ x for t in span}
    tried = survive = 0
    for i, s in enumerate(signs):
        v = sorted(x for x in allowed if s & ~x in span)
        w = set(v)
        for j, x in enumerate(v):
            for y in v[j:]:
                if x & y:
                    continue
                z = U ^ x ^ y
                if y > z or z not in w:
                    continue
                tried += 1
                if all(
                    (a & s) | (b & ~s) in allowed for a, b in permutations((x, y, z), 2)
                ):
                    survive |= 1 << i
    return tried, survive


def orbit(s):
    return {move(s, g) ^ h for g in G for h in (0, U)}


def main():
    if not __debug__:
        raise SystemExit("Enable assertions for verification")
    eq = equalities()
    excluded = {
        0x124,
        0x125,
        0x127,
        0x136,
        0x137,
        0x357,
        0x35E,
        0x356,
        0x359,
        0x1248,
        0x127B,
    }
    # Every transposition swaps two of the three partitions. Verify the
    # induced permutation and its parity directly for all twenty-four letters.
    for p in P:
        d = tuple((p[0] ^ p[i]) - 1 for i in (1, 2, 3))
        assert sorted(d) == [0, 1, 2] and parity(p) == parity(d)
    seen = set()
    possible = set()
    for s in (0x2480, 0x24A0, 0x6AC0):
        signs = [s ^ switch(i) for i in range(64)]
        assert len(set(signs)) == 64 and all(t & 1 == 0 for t in signs)
        both = {t ^ flip for t in signs for flip in (0, U)}
        group = [g for g in G if move(s, g) in both]
        seen.update(move(t, g) for t in both for g in G)
        families = set()
        for row in DATA.splitlines():
            t, n, code, size, total, result = row.split()
            if int(t, 16) != s:
                continue
            assert sorted(code) == list("0123456789ab")
            x = FULL
            for p, k in zip(E, code):
                x &= eq[p, O[int(k, 16)]]
            f = list(bits(x))
            assert len(f) == int(size)
            images = {sum(1 << move(a, g) for a in f) for g in group}
            assert len(images) == int(n) and not families & images
            families |= images
            tried, survive = quotient(f, signs)
            print(t, code, tried, f"{survive:016x}", flush=True)
            assert tried == int(total) and survive == int(result, 16)
            for i in bits(survive):
                possible.update(orbit(signs[i]))
        cover(s, eq, families)
        print(len(families), "families verified", flush=True)

    def det(m):
        return sum((-1) ** ((u & m).bit_count()) for u in E) - sum(
            (-1) ** ((u & m).bit_count()) for u in O
        )

    assert seen == {s for s in range(U + 1) if det(s)}
    assert seen - possible == set().union(*(orbit(s) for s in excluded))
    print(len(possible), "survivors out of", len(seen), "nonsingular masks")


if __name__ == "__main__":
    main()
