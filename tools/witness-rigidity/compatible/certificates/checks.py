"""Exact integer checks for local certificates and adaptive search."""

from functools import cache
from itertools import combinations


def predicates():
    """All Boolean functions on three bits, under both parity orientations."""
    n = 3
    xs = range(1 << n)
    for table in range(1 << len(xs)):
        def f(x):
            return (table >> x) & 1

        # Intersect every certificate and independently flip each bit.
        sizes, forced = {}, {}
        for x in xs:
            valid = [s for s in xs if all(f(y) == f(x) or (x ^ y) & s for y in xs)]
            sizes[x] = min(s.bit_count() for s in valid)
            forced[x] = [i for i in range(n) if all(s >> i & 1 for s in valid)]
            assert forced[x] == [i for i in range(n) if f(x) != f(x ^ (1 << i))]

        for parity in (0, 1):
            yes = [x for x in xs if x.bit_count() % 2 == parity and f(x)]
            no = [x for x in xs if x.bit_count() % 2 != parity and not f(x)]
            # Work in units of one atom of the residual parity populations.
            diff = len(yes) + len(no) - 4
            r = max((sizes[x] for x in yes), default=0)
            s = max((sizes[x] for x in no), default=0)
            for i in range(n):
                assert diff <= sum(i in forced[x] for x in yes)
            assert (n * (r + s) - r * s) * diff <= r * s * 4
    return 2 * (1 << len(xs))


def optimize(d):
    """Enumerate every partial assignment, minimizing each objective separately."""
    n = 3 * d
    all_fixed = (1 << n) - 1
    pairs = list(combinations(range(3), 2))
    masses = [0, 0]
    accepted = [0, 0]
    complete = []

    for x in range(1 << n):
        vote = [((x >> (j * d)) & ((1 << d) - 1)).bit_count() % 2 == 0
                for j in range(3)]
        side = sum(vote) % 2
        masses[side] += 1
        accepted[side] += sum(vote) >= 2
        choices = frozenset(p for p in pairs if vote[p[0]] == vote[p[1]])
        complete.append((frozenset([sum(vote) >= 2]), choices, (1 - side, side)))

    @cache
    def cell(mask, x):
        if mask == all_fixed:
            return complete[x]
        bit = (all_fixed ^ mask) & -(all_fixed ^ mask)
        a, b, p = cell(mask | bit, x)
        c, e, q = cell(mask | bit, x | bit)
        return a & c, b & e, tuple(i + j for i, j in zip(p, q))

    # Require correctness even at inputs of zero mass on the side being priced.
    @cache
    def cost(mask, x, task):
        row = cell(mask, x)
        if row[task]:
            return (0, 0, 0)
        options = []
        for i in range(n):
            bit = 1 << i
            if mask & bit:
                continue
            a = cost(mask | bit, x, task)
            b = cost(mask | bit, x | bit, task)
            options.append((1 + max(a[0], b[0]),
                            row[2][0] + a[1] + b[1],
                            row[2][1] + a[2] + b[2]))
        return tuple(map(min, zip(*options)))

    for x in range(1 << n):
        least = n
        for mask in range(1 << n):
            verdict, witness, _ = cell(mask, x & mask)
            assert bool(verdict) == bool(witness)
            if verdict:
                least = min(least, mask.bit_count())
        assert least == 2 * d
    assert cell.cache_info().currsize == 3 ** n
    assert 4 * accepted[0] == 3 * masses[0] and 4 * accepted[1] == masses[1]
    result = cost(0, 0, 0)
    assert result == cost(0, 0, 1)
    assert result[0] == n
    assert all(2 * result[i + 1] == masses[i] * 5 * d for i in range(2))
    print(f"d={d} cylinders={3**n} certificate={2*d} "
          f"average={result[1]/masses[0]} depth={n}")


if __name__ == "__main__":
    print(f"oriented three-bit decisions={predicates()}")
    for length in (1, 2, 3):
        optimize(length)
