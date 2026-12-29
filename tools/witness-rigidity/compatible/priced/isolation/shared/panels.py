"""Check simultaneous exchange by enumerating the product of donor projections."""
from collections import defaultdict
from itertools import product
from random import Random

from formulas import interfaces, uses, value


def regions(tree, t):
    """Charge each variable at its first occurrence, in left-to-right order."""
    all_uses = uses(tree)
    assigned, common = set(), set()
    cuts, closed = [], []

    def walk(node):
        if isinstance(node, int):
            if node < 0 or node in assigned:
                return set()
            assigned.add(node)
            return {node}
        rest = walk(node[1]) | walk(node[2])
        if len(rest) <= t:
            return rest
        assert t < len(rest) <= 2*t
        closed.append(rest)
        cuts.append(node)
        counts = uses(node)
        common.update(i for i in counts if counts[i] < all_uses[i])
        return set()

    base = walk(tree)
    assert len(base) <= t
    assert sum(map(len, closed))+len(base) == len(set.union(base, *closed)) == len(all_uses)
    r = max(b.bit_count() for _, _, b in interfaces(tree))
    assert len(common) <= min(sum(n > 1 for n in all_uses.values()), len(cuts)*r)
    assert len(cuts) <= len(all_uses)//(t+1)
    return closed, base, common, cuts


def bits(s):
    return sum(1 << i for i in s)


def check(tree, t, n, tests, omit=None):
    closed, base, common, cuts = regions(tree, t)
    if omit == "common":
        common = set()
    if omit == "tests":
        cuts = []
    cells = defaultdict(list)

    def answer(x):
        return tuple(value(tree, x, w) for w in tests)

    for x in range(1 << n):
        ticket = x & bits(common), tuple(value(c, x, w) for c in cuts for w in tests)
        cells[ticket].append(x)
    assert len(cells) <= 2**(len(common)+len(cuts)*len(tests))
    count = 0
    for cell in cells.values():
        roots = {(x & bits(base), answer(x)) for x in cell}
        domains = [{x & bits(region) for x in cell} for region in closed]
        for (root, expected), parts in product(roots, product(*domains)):
            if answer(root+sum(parts)) != expected:
                return None
            count += 1
    return count, len(cells), len(closed)


def run():
    rng = Random(1241)
    total = cases = largest = 0
    for n in range(4, 8):
        for _ in range(60):
            work = list(range(n))+[rng.randrange(-2, n) for _ in range(8)]
            rng.shuffle(work)
            while len(work) > 1:
                right = work.pop(rng.randrange(len(work)))
                left = work.pop(rng.randrange(len(work)))
                work.append((rng.choice((1, 7, 8, 14)), left, right))
            for t, tests in product((1, 2), [(0,), (1, 2), (0, 1, 2, 3)]):
                count, _, cuts = check(work[0], t, n, tests)
                total += count
                largest = max(largest, cuts)
                cases += 1
    print(cases, "settings,", total, "exchanges, up to", largest, "cuts")
    assert largest >= 3


def controls():
    assert check((14, (8, 0, 1), (8, 0, 2)), 1, 3, (0,), "common") is None
    assert check((14, (8, 0, 1), 2), 1, 3, (0,), "tests") is None
    # Pairwise hybrids of the three donors never realize the all-one word.
    donors = (1, 2, 4)
    assert all((x & u) | (z & ~u) != 7 for x, z, u in product(donors, donors, range(8)))
    assert sum(x & (1 << i) for i, x in enumerate(donors)) == 7
    # A two-edge matching. At four vertices the allowance is one undirected edge.
    # Only the two singleton filters matter. Inside the gap both signs may succeed.
    def conflicts(x):
        return sum((x & e) == e for e in (3, 12))

    def solutions(x):
        if conflicts(x) == 2:
            return {2}
        if conflicts(x) == 1:
            return {0, 2}
        return {x % 2, 1} if x != 1 else {0}

    assert not set.intersection(*(solutions(x) for x in range(16) if conflicts(x) == 0))
    assert all(1 <= len(solutions(x)) <= 2 for x in range(16))
    for x in range(16):
        for k in solutions(x):
            assert conflicts(x) > 0 or k < 2
            assert k == 2 or conflicts(x) <= 1
    print("both missing-message controls, pairwise and promise controls passed")


if __name__ == "__main__":
    run()
    controls()
