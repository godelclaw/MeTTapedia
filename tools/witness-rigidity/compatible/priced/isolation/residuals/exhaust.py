"""All two-bit programs with three Boolean queries and two terminal states."""

from functools import cache
from itertools import product


@cache
def restrict(test, sites, bits):
    return sum(((test >> ((x & ~sites) | (bits & sites))) & 1) << x
               for x in range(4))


def closed_cost(f):
    def families(nodes):
        for g in nodes:
            if g in (0, 15):
                continue
            splits = [{restrict(g, i, 0), restrict(g, i, i)} for i in [1, 2]]
            splits = [s for s in splits if len(s) == 2]
            if any(s <= nodes for s in splits):
                continue
            return min(families(nodes | s) for s in splits)
        return len(nodes)
    return families({f})


def trace(machine, x):
    q = 0
    history = []
    sites = 0
    loop = set()
    free = True
    # Return closed cycles only once the tested set has stopped growing.
    while (q, sites) not in loop:
        history.append((q, sites))
        loop.add((q, sites))
        if q >= len(machine):
            return history, q == len(machine) + 1, free
        bit, low, high = machine[q]
        if sites & bit:
            free = False
        sites |= bit
        q = high if x & bit else low
    return history, False, False


def check(machine, minimum):
    paths = [trace(machine, x) for x in range(4)]
    f = sum(yes << x for x, (_, yes, _) in enumerate(paths))
    left = [0] * 5
    right = [0] * 5
    bank = set()
    for x, (hist, yes, _) in enumerate(paths):
        sites = 0
        for q, past in reversed(hist):
            bank.add(restrict(f, past, x))
            if yes:
                left[q] |= past
                if q < 3:
                    sites |= machine[q][0]
                right[q] |= sites
    live = [a & b for a, b in zip(left, right)]
    classes = {}
    for x, (hist, yes, _) in enumerate(paths):
        if yes:
            for q, past in hist:
                mask = past & live[q]
                code = (q, mask, x & mask)
                g = restrict(f, past, x)
                assert classes.setdefault(code, g) == g
    assert len(bank) <= len(classes) + 1 <= sum(3 ** a.bit_count() for a in live) + 1
    assert f in bank
    for g in bank - {0, 15}:
        assert any(restrict(g, i, 0) != restrict(g, i, i) and
                   {restrict(g, i, 0), restrict(g, i, i)} <= bank for i in [1, 2])
    if all(free for _, _, free in paths):
        states = {q for hist, _, _ in paths for q, _ in hist}
        assert len(bank) <= len(states)
        minimum[f] = min(minimum[f], len(states))
        return 1, 0
    return 0, int(all(free or not yes for _, yes, free in paths) and max(live) != 0)


def path():
    # Coordinates a=1, b=2, u=4 on the path a--b--u.
    machine = [(1, 2, 1), (4, 3, 2), (2, 6, 4), (2, 6, 5), (4, 6, 5)]
    paths = [trace(machine, x) for x in range(8)]
    for x, (_, yes, free) in enumerate(paths):
        assert yes == (not (x & 2 and x & 5))
        assert free == (x != 7)
    assert (2, 5) in paths[5][0] and (2, 1) in paths[2][0]
    assert (4, 3) in paths[2][0]
    # At state 2 the continuation on b=1 rejects after x=5's prefix
    # but can win after x=2's prefix with u=0.
    assert not paths[7][1] and paths[2][1]
    print("path words", len(paths))


def main():
    minimum = [6] * 16
    minimum[0] = minimum[15] = 1  # root terminal
    total = free = mixed = 0
    for machine in product(product([1, 2], range(5), range(5)), repeat=3):
        a, b = check(machine, minimum)
        free += a
        mixed += b
        total += 1
    assert minimum == [closed_cost(f) for f in range(16)]
    print("programs, globally free, accepting-only with live sites", total, free, mixed)
    print("minimum state counts", *minimum)
    path()


if __name__ == "__main__":
    main()
