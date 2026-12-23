"""Cross-check strategy inclusion and price comparisons on finite systems."""

from functools import lru_cache
from itertools import permutations, product


@lru_cache(None)
def plans(n):
    if not n:
        return (0, 1)
    return (0, 1, *product(plans(n - 1), repeat=2))


def profiles(delta, answers, depth):
    # A plan at a hidden state is checked directly against every edge.
    edges = [[(o, y) for o in range(2) for y in range(2)
              if delta & (1 << (4 * x + 2 * o + y))] for x in range(2)]

    def accept(x, w):
        return bool(answers & (1 << (2 * x + w)))

    @lru_cache(None)
    def safe(x, q):
        if isinstance(q, int):
            return accept(x, q)
        return bool(edges[x]) and all(safe(y, q[o]) for o, y in edges[x])

    @lru_cache(None)
    def read(pop, n, guarded):
        # Separately compute the successful linear tests. The two
        # reports are the only choices in a history with one action.
        records = {w for w in range(2) if all(accept(x, w) for x in pop)}
        if n and all(edges[x] for x in pop):
            children = [tuple(sorted({y for x in pop for r, y in edges[x] if r == o}))
                        for o in range(2)]
            rows = [read(child, n - 1, guarded) for child in children]
            # Each record entails the existence of a successful plan
            # in the guarded interpretation.
            if not guarded or all(rows):
                records.add(2)
                for o, row in enumerate(rows):
                    records.update(3 + 2 * e + o for e in row)
        return frozenset(records)

    for states in [(0,), (1,), (0, 1)]:
        solved = sum(1 << i for i, p in enumerate(plans(depth))
                     if all(safe(x, p) for x in states))
        def bits(row):
            return sum(1 << i for i in row)
        yield solved, bits(read(states, depth, True)), bits(read(states, depth, False))


def histories():
    pairs = set()
    neutral = set()
    count = 0
    for table in range(256):
        for answers in range(16):
            for solved, allowed, raw in profiles(table, answers, 2):
                count += 1
                pairs.add((solved, allowed))
                if (answers & 5) == 5:
                    neutral.add((solved, raw))

    for pool in (pairs, neutral):
        for (s, a), (t, b) in product(pool, repeat=2):
            assert (s & ~t == 0) == (a & ~b == 0)
    print(f"{count} initial games, {len(plans(2))} plans, "
          f"{len(pairs)**2} guarded and {len(neutral)**2} neutral profile comparisons")

    # An enabled move from state 0 to a losing state 1 cannot be used.
    left = next(profiles(2, 1, 2))
    right = next(profiles(0, 1, 2))
    assert left[:2] == right[:2] and left[2] != right[2]
    assert next(profiles(2, 5, 2))[0] != next(profiles(0, 5, 2))[0]


def potentials():
    # A transition can be absent, earn one unit, break even, or cost one.
    # Enumerate potentials separately from direct path evaluation.
    cases = 0
    for desc in product((None, -1, 0, 1), repeat=4):
        edges = [(i // 2, i % 2, v) for i, v in enumerate(desc) if v is not None]
        for allowance in range(3):
            reachable = {0} | {y for x, y, _ in edges if x == 0}
            valid = [v for v in product(range(allowance + 2), repeat=2)
                     if v[0] <= allowance and
                     all(v[y] <= v[x] + d for x, y, d in edges if x in reachable)]
            # With two states and unit increments, twelve steps suffice
            # to exhaust these allowances on every negative simple cycle.
            frontier = {(0, allowance)}
            seen = set(frontier)
            for _ in range(12):
                frontier = {(y, credit + d) for x, credit in frontier
                            for u, y, d in edges if x == u}
                seen.update(frontier)
            assert bool(valid) == all(c >= 0 for _, c in seen)
            if valid:
                for x in reachable:
                    assert max(v[x] for v in valid) == min(c for y, c in seen if x == y)
            cases += 1
    print(f"{cases} graph and allowance pairs, including negative cycles")


def prices():
    for m in range(1, 8):
        tables = list(permutations(range(m)))
        single = {tuple(sorted(row)) for row in tables}
        joint = {tuple((i, b) for i, v in enumerate(row) for b in range(m) if b <= v)
                 for row in tables}
        assert len(single) == 1 and len(joint) == len(tables)
        assert len({len(profile) for profile in joint}) == 1
    print(f"{len(tables)} incomparable joint profiles at seven outcomes")


if __name__ == "__main__":
    histories()
    potentials()
    prices()
