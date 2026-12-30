"""Trace controls for checking a promise via small sets of unread sites."""

from functools import cache
from itertools import product


@cache
def charge(v, x):
    s = 0
    for i, a in enumerate(v):
        if x >> i & 1:
            s ^= a
    return s


@cache
def ways(v, u):
    return {charge(v, x & u) for x in range(1 << len(v))}


def run(machine, x, guard=None):
    state = 0
    seen = 0
    history = []
    while True:
        if guard:
            v, target, reserve = guard
            if (target ^ charge(v, x & seen)) not in ways(v, reserve & ~seen):
                return False, history
        if state >= len(machine):
            return state == len(machine)+1, history
        i, low, high = machine[state]
        if seen >> i & 1:
            assert guard is None
            return None, history
        history.append(i)
        seen |= 1 << i
        state = high if x >> i & 1 else low


def verify(machine, ref, v, target):
    words = range(1 << len(v))
    good = [x for x in words if charge(v, x) == target]
    if not good or any(ref[x][0] is None for x in good):
        return 0, 0, 0
    span = ways(v, len(words)-1)
    rank = len(span).bit_length()-1
    assert 1 << rank == len(span)
    # Use only bases. This checks coverage with fewer than all small subsets.
    roots = [s for s in words if s.bit_count() == rank and ways(v, s) == span]
    lost = False
    for x in words:
        branches = [run(machine, x, (v, target, s)) for s in roots]
        value, path = ref[x]
        for yes, p in branches:
            assert path[:len(p)] == p
            assert not yes or value and p == path
        if x in good:
            assert (value, path) in branches
            lost |= value and any(not yes for yes, _ in branches)
    return 1, int(any(y is None for y, _ in ref)), int(lost)


def check():
    count = unsafe = lost = 0
    for machine in product(product(range(2), range(5), range(5)), repeat=3):
        ref = [run(machine, x) for x in range(4)]
        for v in [(1, 0), (0, 1), (1, 1)]:
            for a in range(2):
                k, u, l = verify(machine, ref, v, a)
                count += k
                unsafe += u
                lost += l
    print("promise cases, unsafe outside, one root loses an acceptance", count, unsafe, lost)
    # One free choice bit orders two parity sites. Both sites equal one
    # on designated words. Keeping the earlier site alone fails at the cut.
    m = [(2, 1, 2), (0, 3, 3), (1, 4, 4), (1, 6, 6), (0, 6, 6)]
    for x in [3, 7]:
        roots = [s for s in (1, 2) if run(m, x, ((1, 1, 0), 0, s))[0]]
        assert roots == ([2] if x == 3 else [1])
    # Three probes can all be valid on successes, yet repeat on a rejection.
    m = [(0, 4, 1), (1, 2, 4), (1, 3, 3)]
    assert run(m, 1)[0] is None
    assert all(run(m, x)[0] is True for x in (0, 2, 3))


if __name__ == "__main__":
    check()
