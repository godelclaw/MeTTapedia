"""Fixed-position templates, smaller witness cubes and near boundary sizes."""

from formulas import legal

# Four variable names use all four low header values.
def bit(b):
    return [8 + int(b)]


def variable(i):
    return [2*i]


def neg(a):
    return [10] + a


def meet(a, b):
    return [12] + a + b


def join(a, b):
    return [14] + a + b


def parity(rows):
    if not rows:
        return bit(0)
    if len(rows) == 1:
        return variable(rows[0])
    i = len(rows) // 2
    a, b = parity(rows[:i]), parity(rows[i:])
    return join(meet(a, neg(b)), meet(neg(a), b))


def evaluate(word, y):
    # Reverse scan. The zero padding sits below every expression on the stack.
    stack = []
    for z in reversed(word):
        if z < 8:
            assert z % 2 == 0
            stack.append(y >> (z // 2) & 1)
        elif z < 10:
            stack.append(z % 2)
        elif z == 10:
            stack.append(1 - stack.pop())
        elif z == 12:
            stack.append(stack.pop() & stack.pop())
        else:
            assert z == 14
            stack.append(stack.pop() | stack.pop())
    return stack.pop()


def padded(form, bound):
    delta = bound - len(form)
    assert delta >= 2
    tail = bit((delta - 2) % 2 == 0)
    for _ in range(delta - 2):
        tail = neg(tail)
    return meet(form, tail)


def code(x, d, seed):
    label = parity([i for i in range(3) if seed >> (i+1) & 1])
    eq = bit(1)
    for i in range(4):
        lit = variable(i)
        eq = meet(eq, lit if d >> i & 1 else neg(lit))
    active = bit(0)
    guards = bit(1)
    for i in range(4):
        row = label if (i // 2) ^ (seed & 1) else neg(label)
        active = join(active, row)
        guards = meet(guards, join(bit(x >> i & 1), neg(padded(row, 32))))
    body = join(padded(eq, 17), meet(padded(active, 130), guards))
    assert len(body) <= 512
    return bytes(body + [0] * (512 - len(body)))


def layouts():
    taps = None
    tests = extra = 0
    for d in range(8):
        for seed in range(16):
            ref = code(0, d, seed)
            if taps is None:
                taps = []
                for i in range(4):
                    word = code(1 << i, d, seed)
                    diff = [j for j in range(len(ref)) if ref[j] != word[j]]
                    assert len(diff) == 1
                    taps.extend(diff)
                assert len(set(taps)) == 4
            for x in range(16):
                word = code(x, d, seed)
                expected = bytearray(ref)
                for i, j in enumerate(taps):
                    expected[j] ^= x >> i & 1
                assert word == expected
                for y in range(16):
                    actual = evaluate(word, y)
                    a = (seed & 1) ^ ((seed >> 1 & y).bit_count() & 1)
                    assert actual == (y == d or (x >> (2*a)) & 3 == 3)
                    if y >= 8 and actual:
                        extra += 1
                        assert not legal(x) and evaluate(word, y-8)
                    tests += 1
    assert extra > 0
    print(taps, tests, "assignment checks,", extra, "witnesses outside the subcube")


def sizes():
    total = 0
    for t in range(13, 121):
        v = (1 << t) // 100
        v -= v % 2
        n = t*t
        k = (n-1).bit_length()
        r = 1+100*(2+3*t*4**k)
        cap = 1+3*n+(1+v*(r+1))+(1+v*(r+4))+2
        aligned = 1+3*n+(1+v*(r+3))+(1+v*(r+6))+2+4
        assert aligned <= 2*cap
        b = 2*cap*(k+2)
        assert b <= 12000*v*t**6
        for d in range(1+(t-13)//9):
            count = b**d
            q = 1 << t
            h = (2*count*q*(q-1)-1).bit_length()
            assert h <= n
            assert 8*((1 << h)*count+1) <= 1280000*count**2*v**2 + 8
            total += 1
    print(total, "dimension checks")


if __name__ == "__main__":
    layouts()
    sizes()
