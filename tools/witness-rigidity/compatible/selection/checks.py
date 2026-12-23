"""Direct checks of short-circuit evaluation using one order bit per level."""

from collections import Counter


def run(x, h, seed, start=0):
    if not h:
        return bool(x >> start & 1), 1
    half = 1 << (h - 1)
    first, second = start, start + half
    if seed & 1:
        first, second = second, first
    a, n = run(x, h - 1, seed >> 1, first)
    if not a:
        return True, n
    b, m = run(x, h - 1, seed >> 1, second)
    return not b, n + m


def evaluate(x, h):
    # A separate bottom-up calculation inspects the full input.
    values = [bool(x >> i & 1) for i in range(1 << h)]
    while len(values) > 1:
        values = [not (a and b) for a, b in zip(values[::2], values[1::2])]
    return values[0]


def profile(h):
    yes = no = 1
    for _ in range(h):
        yes, no = yes + 2 * no, 4 * yes
    return yes, no


def exhaustive():
    for h in range(5):
        n = 1 << h
        raw = {False: 0, True: 0}
        alt = 0
        for x in range(1 << n):
            value = evaluate(x, h)
            alt += (-1) ** x.bit_count() * value
            reads = 0
            for seed in range(n):
                b, cost = run(x, h, seed)
                assert b == value and 1 <= cost <= n
                reads += cost
            raw[value] = max(raw[value], reads)
        assert abs(alt) == 1
        assert (raw[True], raw[False]) == profile(h)
        print(h, "levels,", 1 << n, "inputs, signed sum", alt, "maxima", profile(h))


def worst_rows():
    # A true row uses a true left child and a false right child.
    # A false row uses two copies of that level's true row.
    # Retain the joint cost of the two rows under each common seed.
    joint = Counter({(1, 1): 1})
    for h in range(1, 21):
        new = Counter()
        for (t, f), count in joint.items():
            new[t + f, 2 * t] += count
            new[f, 2 * t] += count
        joint = new
        n = 1 << h
        totals = tuple(sum(pair[j] * c for pair, c in joint.items()) for j in range(2))
        assert totals == profile(h)
        assert sum(joint.values()) == n
        r = 2 * max(totals) // n
        fast = [sum(c for pair, c in joint.items() if pair[j] <= r) for j in range(2)]
        assert all(2 * c > n for c in fast)
    assert (r, n - r, (n + r - 1) // r) == (76543, 972033, 14)
    print("Depth 20, budget", r, "success counts on the two worst-total rows", fast)


def repeat():
    # Replacing a random order bit by a fixed one invalidates the profile.
    n = 8
    costs = [sum(run(x, 3, seed & ~1)[1] for seed in range(n)) for x in range(1 << n)]
    assert max(costs) > max(profile(3))


if __name__ == "__main__":
    exhaustive()
    worst_rows()
    repeat()
