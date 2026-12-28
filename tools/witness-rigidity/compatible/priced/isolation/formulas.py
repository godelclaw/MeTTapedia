"""Parse concrete prefix trees and test all filters on two disjoint edges."""

from itertools import product

# Three variable headers and four connective/constant headers, each with a data bit.
BIT, NEG, AND, OR = 3, 4, 5, 6


def bit(b):
    return [2 * BIT + b]


def variable(i):
    return [2 * i]


def neg(f):
    return [2 * NEG] + f


def join(a, b):
    return [2 * OR] + a + b


def meet(a, b):
    return [2 * AND] + a + b


def parity(rows):
    if not rows:
        return bit(0)
    if len(rows) == 1:
        return variable(rows[0])
    i = len(rows) // 2
    a, b = parity(rows[:i]), parity(rows[i:])
    return join(meet(a, neg(b)), meet(neg(a), b))


def code(x, d, seed):
    test = parity([i for i in range(3) if seed >> (i+1) & 1])
    assert len(test) + 2 <= 3 * 4**2
    eq = bit(1)
    for i in range(3):
        lit = variable(i)
        eq = meet(eq, lit if d >> i & 1 else neg(lit))
    active = bit(0)
    guards = bit(1)
    for i in range(4):
        # The first edge has label zero, the second has label one.
        row = test if (i // 2) ^ (seed & 1) else neg(test)
        active = join(active, row)
        guards = meet(guards, join(bit(x >> i & 1), neg(row)))
    body = join(eq, meet(active, guards))
    assert len(body) <= 512
    return bytes(body + [0] * (512 - len(body)))


def evaluate(word, y):
    stream = iter(word)

    def visit():
        tag, data = divmod(next(stream), 2)
        if tag == BIT:
            return data
        assert data == 0
        if tag < BIT:
            return y >> tag & 1
        a = visit()
        if tag == NEG:
            return 1 - a
        b = visit()
        assert tag in (AND, OR)
        return a & b if tag == AND else a | b

    result = visit()
    assert not any(stream)
    return result


def legal(x):
    return x & 3 != 3 and x & 12 != 12


def main():
    words = good = bad = successes = 0
    for d, seed in product(range(8), range(16)):
        labels = [(seed & 1) ^ ((seed >> 1 & y).bit_count() & 1) for y in range(8)]
        codes = [code(x, d, seed) for x in range(16)]
        changed = []
        for i in range(4):
            diff = [j for j, (a, b) in enumerate(zip(codes[0], codes[1 << i])) if a != b]
            assert len(diff) == 1
            j = diff[0]
            assert codes[0][j] ^ codes[1 << i][j] == 1
            changed.append(j)
        assert len(set(changed)) == 4
        sat = []
        for x, word in enumerate(codes):
            expected = bytearray(codes[0])
            for i, j in enumerate(changed):
                expected[j] ^= x >> i & 1
            assert expected == word
            models = sum(evaluate(word, y) << y for y in range(8))
            oracle = 1 << d
            for y, a in enumerate(labels):
                if (x >> (2*a)) & 3 == 3:
                    oracle |= 1 << y
            assert models == oracle
            assert not legal(x) or oracle == 1 << d
            sat.append(models)
            words += 1
        for f in range(256):
            has = bool(f >> d & 1)
            covered = not has or {labels[y] for y in range(8) if y != d and f >> y & 1} == {0, 1}
            accepted = [x for x in range(16) if (sat[x] & f).bit_count() == 1]
            successes += len(accepted)
            assert covered == all(legal(x) == has for x in accepted)
            if covered:
                good += 1
            else:
                bad += 1
                assert len({legal(x) for x in accepted}) == 2
    assert min(good, bad) > 0
    print(words, "words,", good, "compatible columns,", bad, "collisions,", successes, "successes")


if __name__ == "__main__":
    main()
