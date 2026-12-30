"""Signed projection, pinned promises and the certificate criterion on small cubes."""
from functools import cache
from itertools import product


def tally(v, x, m):
    return sum(a for i, a in enumerate(v) if x >> i & 1) % m


@cache
def short(table):
    # Maximum length of a sublist on which every deletion changes the range.
    forms = []
    best = 0
    for s in range(len(table)):
        forms.append({table[t] for t in range(s+1) if t & ~s == 0})
        if all(forms[s] != forms[s ^ (1 << i)] for i in range(s.bit_length()) if s >> i & 1):
            best = max(best, s.bit_count())
    return best


def projections():
    tests = smaller = sensitive = pins = 0
    for m in (2, 3, 4):
        for v in product(range(m), repeat=3):
            values = [tally(v, x, m) for x in range(8)]
            for tap in product((-1, 0, 1, 2), repeat=3):
                for flips in range(8):
                    offset = values[flips]
                    u = [sum((-v[j] if flips >> j & 1 else v[j])
                             for j in range(3) if tap[j] == i) % m for i in range(3)]
                    table = tuple(tally(u, x, m) for x in range(8))
                    for x, val in enumerate(table):
                        y = flips
                        for j, i in enumerate(tap):
                            if i >= 0 and x >> i & 1:
                                y ^= 1 << j
                        assert values[y] == (offset + val) % m
                    assert len(set(table)) <= len(set(values))
                    smaller += len(set(table)) < len(set(values))
                    sensitive += table[0] != values[flips]
                    tests += 1
                    for s in range(8):
                        paired = tuple((val, (s & x).bit_count()) for x, val in enumerate(table))
                        assert short(paired) <= short(table) + s.bit_count()
                        pins += 1
    print("projections, strict losses, nonzero offsets, pin tests", tests, smaller, sensitive, pins)


def prices():
    # One potential output, allowed on an arbitrary subset of inputs.
    # A vertex cover by pinned zeros is equivalent to hitting every
    # forbidden word in the allowed set at one of its nonzero positions.
    totals = [0]*4
    legal = {0, 1, 2, 4, 5}
    for outputs in range(256):
        allowed = {y for y in range(8) if outputs >> y & 1}
        for x in allowed & legal:
            cert = [s for s in range(8) if not x & s and all(y & s for y in allowed-legal)]
            assert cert
            totals[min(s.bit_count() for s in cert)] += 1
    print("numbers of positive pairs by minimum pins", totals)
    assert sum(totals) == 640 and all(totals[:3])


if __name__ == "__main__":
    projections()
    prices()
