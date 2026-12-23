"""Controller size in the countdown. Recompute the dynamics independently."""

from itertools import product


def step(s, i):
    low = (1 << i) - 1
    bit = 1 << i
    out = s & ~bit
    if s & bit:
        out |= low
    if s & low:
        out |= bit
    return out


def subsets(cell):
    x = cell
    while x:
        yield x
        x = (x - 1) & cell


def partitions(size, cells=()):
    if not size:
        yield cells
        return
    bit = 1 << (size - 1)
    yield from partitions(size - 1, (*cells, bit))
    for j in range(len(cells)):
        yield from partitions(size - 1, (*cells[:j], cells[j] | bit, *cells[j+1:]))


def controller(cells):
    code = {}
    for c in cells:
        top = 1 << (c.bit_length() - 1)
        for s in subsets(c):
            code[s] = s | top
    table = {}
    for state in set(code.values()):
        i = (state & -state).bit_length() - 1
        table[state] = (i, {c: code.get(step(state, i) & c) for c in cells})
    return code, table


def check_tables():
    count, tests = 0, 0
    for size in range(1, 9):
        for cells in partitions(size):
            count += 1
            code, table = controller(cells)
            assert len(table) == sum(1 << (c.bit_count() - 1) for c in cells)
            cost = {0: 0}
            for rank, s in enumerate(sorted(code), start=1):
                tests += 1
                a, updates = table[code[s]]
                assert 1 << a == s & -s
                after = step(s, a)
                for c in cells:
                    child = after & c
                    if child:
                        assert updates[c] == code[child]
                cost[s] = 1 + max(cost[after & c] for c in cells)
                assert cost[s] == rank
    print(f"Tested {count} partitions and {tests} initial populations")


def works(word, loop, init):
    s, pc = init, 0
    seen = set()
    length = 0
    while s:
        length += 1
        if (s, pc) in seen:
            return None
        seen.add((s, pc))
        s = step(s, word[pc])
        pc = loop if pc + 1 == len(word) else pc + 1
    return length


def check_orbits():
    # A finite controller receiving only one report produces a word
    # followed by a loop. Enumerate every smaller such controller.
    total = 0
    for n in range(1, 5):
        threshold = 1 << (n - 1)
        for length in range(1, threshold):
            for word in product(range(n), repeat=length):
                for loop in range(length):
                    total += 1
                    assert works(word, loop, (1 << n) - 1) is None
    print(f"Rejected {total} shorter orbits through four states")


def ruler(i):
    return ((i + 1) & -(i + 1)).bit_length() - 1


def exact_clock():
    tests = 0
    for m in range(1, 13):
        deadline = (1 << m) - 1
        word = [ruler(t) for t in range(deadline)]
        active = deadline
        for action in word:
            assert step(active, action) == active - 1
            active -= 1
        assert active == 0
        for p in range(1, 31):
            for r in range(1, min(70, (deadline + p - 1) // p) + 1):
                tests += 1
                budget = p * r
                emit = any(word[budget:] == word[budget - k * p:deadline - k * p]
                           for k in range(1, r + 1)) if budget < deadline else True
                predicted = budget + (p & -p) * (1 << (r.bit_length() - 1)) >= deadline + 1
                assert emit == predicted, (m, p, r)
                half = 1 << (m - 1)
                if budget >= half:
                    period = ((half + p - 1) // p) * p
                    cycle = word[:half] + [0] * (period - half)
                    s = deadline
                    for a in cycle + cycle[:half - 1]:
                        s = step(s, a)
                    assert s == 0
    print(f"Checked {tests} timer and memory budgets")


def frontier(p, r, value):
    size = p * r
    if value <= size:
        return value
    return min((value + period - q
                for period in range(p, size + 1, p) for q in range(1, period + 1)
                if value + period - q < size + (q & -q)), default=None)


def optimum(m, p, r, states):
    size = p * r
    answer = {s: None for s in states}
    for word in product(range(m), repeat=size):
        for loop in range(0, size, p):
            for s in states:
                t = works(word, loop, s)
                if t is not None and (answer[s] is None or t < answer[s]):
                    answer[s] = t
    for s, t in answer.items():
        assert t == frontier(p, r, s), (m, p, r, s, t, frontier(p, r, s))
    return answer


def check_frontier():
    cases = 0
    for m in range(1, 4):
        for p in range(1, 2**m):
            for r in range(1, (2**m - 1) // p + 1):
                cases += len(optimum(m, p, r, range(1 << m)))
    print(f"Matched {cases} optima by direct enumeration through three states")
    for p, r in [(3, 3), (9, 1), (5, 2)]:
        print(f"Four states, p={p}, r={r}, optimum {optimum(4, p, r, [15])[15]}")
    for m in range(2, 10):
        target = (1 << m) - 1
        for p in range(1 << (m - 1), 1 << m):
            expect = p - 1 + (1 << (target - p).bit_length())
            assert frontier(p, 1, target) == expect


if __name__ == "__main__":
    check_tables()
    check_orbits()
    exact_clock()

    check_frontier()
