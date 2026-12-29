"""Exact integer checks for the overlap ratio and the partially revealed product law."""
from collections import defaultdict
from fractions import Fraction
from itertools import product


def prices():
    checked = omitted = 0
    for k in (1, 2, 179, 17900):
        mass = {0: k, 1: 1, 2: 1}
        t = Fraction(1, k + 1)

        def observed(x, mask):
            return sum(w for y, w in mass.items() if not (x ^ y) & mask)

        for x, left, right in product(mass, range(4), range(4)):
            shared = (left & right).bit_count()
            split = bool(left & 1 and right & 2 or right & 1 and left & 2)
            price = Fraction((k + 2) * observed(x, left | right),
                             observed(x, left) * observed(x, right))
            if x and shared:
                omitted += price * (1 - t)**shared > (1 + t)**split
                continue
            assert price * (1 - t)**shared <= (1 + t)**(split and x != 0)
            checked += 1
    assert omitted > 0
    print("prices", checked, "violations without the hypothesis", omitted)


def sets():
    checked = 0
    smallest = Fraction(1)
    for n in range(9):
        for labels in product(range(3), repeat=n):
            # Labels mark compulsory, tested and other occupied positions.
            mask = sum(1 << i for i in range(n) if labels[i] == 0)
            extra = sum(1 << i for i in range(n) if labels[i] == 1)
            total = adequate = omitted = 0
            for t in range(1 << n):
                if mask & ~t:
                    continue
                count = 99**t.bit_count()
                missing = (extra & ~t).bit_count()
                total += count
                adequate += count * (50 * missing <= extra.bit_count())
                omitted += count * missing
            assert total == 99**mask.bit_count() * 100**(n - mask.bit_count())
            assert omitted * 100 == total * extra.bit_count()
            assert 2 * adequate >= total
            smallest = min(smallest, Fraction(adequate, total))
            checked += 1
    print("partitions", checked, "minimum conditional fraction", smallest)


def messages(n):
    joint = defaultdict(dict)
    for x in product(range(3), repeat=n):
        choices = [(0, a) if a else (0,) for a in x]
        for msg in product(*choices):
            # One possible value per position. A nonzero value reveals the orientation.
            joint[msg][x] = 17900**x.count(0) * 99**(n - msg.count(0))
    assert sum(sum(row.values()) for row in joint.values()) == 18100**n
    for msg, row in joint.items():
        fixed = n - msg.count(0)
        assert len(row) == 3**(n - fixed)
        assert sum(row.values()) == 99**fixed * 17902**(n - fixed)
        for i in range(n):
            if msg[i]:
                assert all(x[i] == msg[i] for x in row)
                continue
            # Conditional on every exterior configuration, verify the three ratios.
            for x, w in row.items():
                if x[i]:
                    continue
                for a in (1, 2):
                    assert 17900 * row[x[:i] + (a,) + x[i+1:]] == w
    empty = joint[(0,) * n]
    # If adequacy is also reported for a single test, an unreported occupied
    # edge becomes impossible. This would change the conditional law.
    assert n > 0 and sum(w for x, w in empty.items() if x[0]) > 0
    adequate = {x: w for x, w in empty.items() if 50 * int(x[0] != 0) <= int(x[0] != 0)}
    assert all(not x[0] for x in adequate)
    print("messages", len(joint), "joint outcomes", sum(map(len, joint.values())))


if __name__ == "__main__":
    prices()
    sets()
    messages(6)
