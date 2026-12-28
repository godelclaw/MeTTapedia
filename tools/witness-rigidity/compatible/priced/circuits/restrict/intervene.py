"""Exhaustive demand and intervention checks independent of circuit syntax."""

from itertools import product


def support(n, f):
    return sum(
        1 << i
        for i in range(n)
        if any(((f >> x) ^ (f >> (x ^ (1 << i)))) & 1 for x in range(1 << n))
    )


def monotone(g):
    return all(
        not g >> x & 1 or g >> (x | 1 << i) & 1 for x in range(8) for i in range(3)
    )


def intervention():
    d = [support(3, f) for f in range(256)]
    increasing = list(filter(monotone, range(256)))
    assert len(increasing) == 20
    cert = correction = need_test = skipped = 0
    for g in increasing:
        if g in (0, 255):
            continue
        for low, high in product(range(256), repeat=2):
            f = low & g | high & ~g
            if g & ~f:
                skipped += 1
                assert (g | high) != f
                continue
            if f in (g, 255):
                continue
            cert += 1
            assert g | high == f and high not in (0, 255)
            extra = high != f
            correction += extra
            actual = d[low] | d[high]
            need_test += bool(d[f] & ~actual)
            assert d[f] & ~(actual | d[g]) == 0
            assert (actual | d[g]).bit_count() + (low != high) >= d[
                f
            ].bit_count() + extra
    print(
        "strict certificates, corrections, missing inputs without the test, invalid certificates",
        cert,
        correction,
        need_test,
        skipped,
    )
    assert min(cert, correction, need_test, skipped) > 0


def pulse(m):
    # Maximal number of drops over all increasing chains by the last
    # pair of adjacent cube vertices.
    end = sum(2 << (2 * i) for i in range(m))
    depth = []
    value = []
    for x in range(1 << (2 * m)):
        accepting = bool(x & ~(x >> 1) & (end >> 1))
        value.append(accepting)
        best = 0
        for i in range(2 * m):
            if x >> i & 1:
                y = x ^ (1 << i)
                best = max(best, depth[y] + int(value[y] and not accepting))
        depth.append(best)
        assert best <= (x & end).bit_count()
    assert depth[-1] == m
    return depth[-1]


if __name__ == "__main__":
    intervention()
    print("maximum drops", [pulse(m) for m in range(10)])
