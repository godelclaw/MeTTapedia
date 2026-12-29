"""Check variable-length cuts and stability even with loops and missing exits."""
from itertools import product


def walk(machine, x, start, target):
    state = start
    seen = set()
    log = []
    while state != target and state not in seen and state < len(machine):
        seen.add(state)
        p, zero, one = machine[state]
        log.append((state, p))
        state = (zero, one)[(x >> p) & 1]
    return state == target, log


def observe(machine, x, start, target):
    ok, log = walk(machine, x, start, target)
    if not ok:
        return False, 3
    return True, sum(1 << p for p in {p for _, p in log})


def windows():
    tested = comparisons = failures = naive = 0
    for machine in product(tuple(product(range(2), range(4), range(4))), repeat=2):
        for start, target in product(range(4), repeat=2):
            views = [observe(machine, x, start, target) for x in range(4)]
            for x, (ok, mask) in enumerate(views):
                tested += 1
                failures += not ok
                for y, (other, support) in enumerate(views):
                    if (x ^ y) & mask == 0:
                        comparisons += 1
                        assert (other, support) == (ok, mask)
                    if not ok and other:
                        # Empty observation on failure would force agreement here.
                        naive += 1
    assert naive
    print("Endpoint checks, comparisons, failures, empty-mask violations")
    print(tested, comparisons, failures, naive)


def first_times(sequence, k):
    boundaries = [0]
    seen = set()
    for j, p in enumerate(sequence, 1):
        if p not in seen:
            seen.add(p)
            if len(seen) % k == 0:
                boundaries.append(j)
    boundaries.append(len(sequence))
    return boundaries


def traces():
    cuts = repeated = empty = over = 0
    for length in range(9):
        for row in product(range(3), repeat=length):
            twice = {p for p in set(row) if row.count(p) >= 2}
            for k in (1, 2, 3):
                indices = first_times(row, k)
                parts = [row[i:j] for i, j in zip(indices, indices[1:])]
                counts = [sum(p in part for part in parts) for p in range(3)]
                assert len(parts) <= 3//k+1
                assert {p for p in range(3) if counts[p] >= 2} <= twice
                cuts += 1
                repeated += len(twice) < length - len(set(row))
                for part in parts:
                    assert sum(counts[p] == 1 for p in set(part)) <= k
                    empty += not part
                    over += len(set(part)) > k
    assert min(repeated, empty, over)
    print("Cut systems, strict savings, empty windows, oversized read sets")
    print(cuts, repeated, empty, over)


def replay():
    paths = segments = 0
    for machine in product(tuple(product(range(2), range(5), range(5))), repeat=3):
        for x in range(4):
            ok, log = walk(machine, x, 0, 3)
            if not ok:
                continue
            paths += 1
            states = [s for s, _ in log] + [3]
            assert len(states) == len(set(states))
            indices = first_times([p for _, p in log], 1)
            for i, j in zip(indices, indices[1:]):
                assert walk(machine, x, states[i], states[j]) == (True, log[i:j])
                segments += 1
    print("Accepting paths and reconstructed windows", paths, segments)


if __name__ == "__main__":
    windows()
    traces()
    replay()
