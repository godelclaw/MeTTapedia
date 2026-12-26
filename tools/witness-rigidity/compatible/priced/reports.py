"""All old test families and all targets on three elements, with no promise on the input."""

from functools import cache
from itertools import combinations
from math import inf


def subsets(a):
    for k in range(len(a) + 1):
        for b in combinations(a, k):
            yield frozenset(b)


universe = frozenset(range(3))
worlds = frozenset(subsets(universe))


def decision(s, a):
    return {bool(s & a)}


def choice(s, a):
    return s & a or {None}


def answers(s, tests):
    return frozenset(q for q in tests if q & s)


def fixed(tests, target, task):
    # Every collection of inputs giving identical replies must have a common answer.
    cells = {}
    for s in worlds:
        report = answers(s, tests)
        options = set(task(s, target))
        if report not in cells:
            cells[report] = options
        else:
            cells[report] &= options
        if not cells[report]:
            return False
    return True


def adaptive(tests, target, task):
    # Enumerate binary query trees by their remaining possible inputs.
    @cache
    def depth(possible):
        options = [set(task(s, target)) for s in possible]
        if set.intersection(*options):
            return 0
        best = inf
        for q in tests:
            yes = frozenset(s for s in possible if q & s)
            if yes and yes != possible:
                best = min(best, 1 + max(depth(yes), depth(possible - yes)))
        return best

    return depth(worlds)


def peels(tests, target):
    d = target
    while d:
        singles = [q & d for q in tests if q <= target and len(q & d) == 1]
        if not singles:
            return False
        d = d.difference(*singles)
    return True


def check():
    count = gaps = 0
    for tests in subsets(worlds):
        reports = {s: answers(s, tests) for s in worlds}
        for target in worlds:
            count += 1
            safe = all(not (d <= s and reports[d] == reports[s]) or
                       decision(s, target) == decision(d, target)
                       for s in worlds for d in worlds)
            clean = [q for q in tests if q <= target]
            cover = min((len(l) for l in subsets(clean) if set().union(*l) == target),
                        default=inf)
            assert safe == (cover < inf) == fixed(tests, target, decision)
            assert adaptive(tests, target, decision) == cover
            static = min((len(l) for l in subsets(tests) if fixed(l, target, choice)),
                         default=inf)
            tree = adaptive(tests, target, choice)
            assert peels(tests, target) == (tree < inf) == (static < inf)
            if tree < inf:
                assert safe and static == len(target) and len(target) < 2**tree
            if set(subsets(target)) <= tests:
                assert tree == len(target).bit_length()
            gaps += safe and static == inf
    print(count, "interfaces and targets,", gaps, "decidable without extraction")


if __name__ == "__main__":
    check()
