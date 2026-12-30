"""An explicit six-bit to five-bit projection that increases the optimum."""

from functools import cache


def tables(identify):
    n = 5 if identify else 6
    full = 2**(1 << n) - 1
    a, b, c, d, e, copy = [full ^ (full//(1 + 2**(1 << (i % n)))) for i in range(6)]

    def mux(x, lo, hi):
        return (lo & ~x) | (hi & x)

    u = mux(d, e, full ^ copy)
    v = mux(c, full, u)
    w = mux(b, e, v)
    z = mux(b, v, u)
    return n, mux(a, z, w)


def minimum(n, f):
    full = 2**(1 << n) - 1
    masks = [(1 << i, full//(1 + 2**(1 << i))) for i in range(n)]

    @cache
    def pairs(g):
        options = []
        for step, mask in masks:
            a = g & mask
            b = (g >> step) & mask
            if a != b:
                options.append({a | a << step, b | b << step})
        return options

    if not pairs(f):
        return 1

    def close(bank, pending, limit):
        if len(bank) > limit:
            return False
        if not pending:
            return True
        g = min(pending, key=lambda x: len(pairs(x)))
        for p in pairs(g):
            extra = p - bank
            if close(bank | extra, (pending - {g}) | extra, limit):
                return True
        return False

    # Both terminals are forced when the function is nonconstant.
    for k in range(len(pairs(f)) + 2, 2**n + 2):
        if close({f, 0, full}, {f}, k):
            return k
    raise AssertionError("the complete decision tree suffices")


def main():
    for identify in (False, True):
        n, f = tables(identify)
        result = minimum(n, f)
        assert result == (10 if identify else 9)
        print(n, "bits, minimum size", result)
    g = tables(False)[1]
    assert all(f >> x & 1 == g >> (x + 32*(x & 1)) & 1 for x in range(32))
    # Every literal is essential in the original diagram.
    for i in range(6):
        assert any((g >> x ^ g >> (x ^ (1 << i))) & 1 for x in range(64))


if __name__ == "__main__":
    main()
