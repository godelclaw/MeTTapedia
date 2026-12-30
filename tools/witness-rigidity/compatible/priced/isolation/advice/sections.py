"""Enumerate residual predicates at every cut of small finite sums."""

from itertools import product


def check(n, size, parity):
    full = range(1 << n)
    totals = range(size)
    add = (lambda x, y: x ^ y) if parity else (lambda x, y: (x+y) % size)
    count = dead = empty = 0
    for v in product(totals, repeat=n):
        values = [0]
        for a in v:
            values += [add(x, a) for x in values]
        for u in full:
            left = [x for x in full if not x & u]
            right = [x for x in full if not x & ~u]
            prefix = {values[x] for x in left}
            suffix = {values[y] for y in right}
            for a in totals:
                live = {b for b in prefix if any(add(b, c) == a for c in suffix)}
                table = {tuple(values[x | y] == a for y in right) for x in left}
                live_states = {row for row in table if any(row)}
                assert len(live_states) == len(live)
                assert len(table) == len(live) + (live != prefix)
                assert len(table) <= len(prefix)
                if parity and a in values:
                    assert len(live) == len(prefix & suffix)
                empty += not live
                dead += live != prefix
                count += 1
    print("sites, order, parity, cuts, dead residual, impossible target",
          n, size, parity, count, dead, empty)


def separate():
    # The binary intersection formula can fail for a cyclic group of order three.
    prefix = suffix = {0, 1}
    target = 0
    live = {x for x in prefix if any((x+y) % 3 == target for y in suffix)}
    assert len(live) == 1 and len(prefix & suffix) == 2


if __name__ == "__main__":
    separate()
    check(4, 4, True)
    check(3, 8, True)
    check(4, 3, False)
    check(4, 4, False)
