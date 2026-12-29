"""Search all safe directed supports, allowing nonmonotone acceptance."""
from itertools import product


def sub(x, z):
    return x & z == x


def members(mask):
    while mask:
        u = mask & -mask
        yield u.bit_length() - 1
        mask ^= u


def minimal(A):
    return {x for x in A if not any(z != x and sub(z, x) for z in A)}


def directed(A):
    return all(any(sub(u, x) and sub(u, z) for u in A) for x in A for z in A)


def accepted(n, d, supports, tests):
    # For every input, record every successful index in the list of all columns.
    # An arbitrary decoder exists on precisely those lists with no conflicts.
    observations = [0, 0]
    for x, good in tests:
        models = 1 << d
        for y, S in enumerate(supports):
            if x in S:
                models |= 1 << (y + (y >= d))
        observations[good] |= single[n, models]
    return observations[0] & observations[1]


def attainable(n, d, supports, tests):
    return {accepted(n, d, choice, tests) for choice in product(supports, repeat=n - 1)}


if __name__ == "__main__":
    single = {(n, m): sum(1 << c for c in range(1 << n) if (c & m).bit_count() == 1)
              for n in range(1, 7) for m in range(1 << n)}
    problems = tables = cases = maps = 0
    for v, limit in [(2, 6), (3, 4)]:
        cube = range(1 << v)
        instances = {}
        for code in range(1, 1 << ((1 << v) - 1)):
            names = set(members(code << 1))
            bad = frozenset(x for x in cube if any(sub(z, x) for z in names))
            basis = minimal(bad)
            assert basis <= names
            for i in range(v):
                assert sum(x >> i & 1 for x in basis) <= sum(x >> i & 1 for x in names)
            tables += 1
            instances[bad] = basis
        for bad, basis in instances.items():
            tests = [(x, int(x not in bad)) for x in cube]
            all_safe = [set(members(m)) for m in range(1 << len(cube)) if set(members(m)) <= bad]
            choices = [S for S in all_safe if directed(S)]
            principal = [set()] + [{x for x in cube if sub(a, x)} for a in basis]
            assert all(len(S & basis) <= 1 for S in choices)
            assert all(S in choices for S in principal)
            problems += 1
            for n in range(1, limit + 1):
                masks = []
                for d in range(n):
                    raw = attainable(n, d, choices, tests)
                    slim = attainable(n, d, principal, tests)
                    maps += len(choices) ** (n - 1)
                    assert slim <= raw
                    assert all(any(a & b == b for b in slim) for a in raw)
                    masks.append(slim)
                for k in (1, 2):
                    blocked = 0
                    for cols in product(range(1 << n), repeat=k):
                        query = sum(1 << c for c in set(cols))
                        blocked += not any(not (a & query) for ms in masks for a in ms)
                        cases += 1
                    assert (blocked == 0) == (n > k * len(basis))
    # If two distinct minimal inputs can share one point, one column can suffice
    # to exhibit the difference. With two points and a full column, an arbitrary
    # support succeeds. Every directed one fails.
    Y = {1, 2, 3}
    tests = [(x, int(x == 0)) for x in range(4)]
    assert not directed(Y)
    assert not accepted(2, 0, [Y], tests) & (1 << 3)
    assert all(a & (1 << 3) for a in attainable(2, 0, [set(), {1, 3}, {2, 3}], tests))
    # Directedness allows nonmonotone and non-meet-closed supports.
    S = {1, 7, 11}
    assert directed(S) and (7 & 11) not in S
    print(problems, "predicates,", tables, "tables,", maps, "supports,", cases, "lists")
