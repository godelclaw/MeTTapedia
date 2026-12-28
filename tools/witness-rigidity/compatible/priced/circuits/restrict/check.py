"""Finite controls for restriction with sharing. A bit of a byte is one input assignment."""

from itertools import combinations, product
from functools import lru_cache

ALL = 255
inputs = tuple(sum(((x >> i) & 1) << x for x in range(8)) for i in range(3))
sections = tuple(
    sum(
        1 << x
        for x in range(8)
        if all(b == 2 or ((x >> i) & 1) == b for i, b in enumerate(s))
    )
    for s in product(range(3), repeat=3)
)
active = tuple(
    sum(1 << i for i, w in enumerate(inputs) if 0 < (w & s) < s) for s in sections
)


def live(p):
    return sum(1 << i for i, s in enumerate(sections) if 0 < (p & s) < s)


varies = tuple(map(live, range(256)))


def support(p):
    return sum(
        1 << i
        for i in range(3)
        if any(((p >> x) ^ (p >> (x ^ (1 << i)))) & 1 for x in range(8))
    )


deps = tuple(map(support, range(256)))


@lru_cache(None)
def fail_mask(p, saved):
    return sum(
        1 << i for i, a in enumerate(active) if (deps[p] & ~a).bit_count() > saved
    )


# Each entry of costs records the sections with a particular number
# of savings. We charge every binary gate with two varying inputs,
# even if the answer could be simplified by another identity.
def step(costs, p, q):
    both = varies[p] & varies[q]
    return tuple((a & both) | (b & ~both) for a, b in zip(costs + (0,), (0,) + costs))


counts = [0, 0, 0, 0]
best = [10, 10]
maj = (inputs[0] & inputs[1]) | (inputs[0] & inputs[2]) | (inputs[1] & inputs[2])


def visit(wires, costs, inverted, used, shared):
    p = wires[-1]
    n = len(costs) - 1
    counts[0] += 1
    counts[1] += bool(shared)
    for saved, mask in enumerate(costs):
        bad = mask & fail_mask(p, saved)
        assert not bad & varies[p]
        counts[2] += bad.bit_count()
        counts[3] += (mask & varies[p]).bit_count()
    if p == maj:
        best[inverted] = min(best[inverted], n)
    if not inverted:
        for i, u in enumerate(wires):
            if (u ^ ALL) not in wires:
                visit(
                    wires + (u ^ ALL,),
                    costs,
                    1,
                    used | 1 << i,
                    shared | (used & 1 << i),
                )
    if n < 4:
        for i, j in combinations(range(len(wires)), 2):
            u, v = wires[i], wires[j]
            touched = (1 << i) | (1 << j)
            for w in (u & v, u | v):
                if w not in wires:
                    visit(
                        wires + (w,),
                        step(costs, u, v),
                        inverted,
                        used | touched,
                        shared | (used & touched),
                    )


def rules():
    assignments = list(product(range(2), repeat=3))
    number = 0
    for table in product(range(2), repeat=8):
        f = dict(zip(assignments, table))
        if not all(f[a, 0, 1] == a and f[1, a, 0] == a for a in range(2)):
            continue
        if not all(
            f[a] <= f[b]
            for a, b in product(assignments, repeat=2)
            if all(x <= y for x, y in zip(a, b))
        ):
            continue
        number += 1
    return number


def projection():
    # A two-input AND under a diagonal projection still has two varying
    # input wires but only one distinct image. The binary gate may remain.
    p, q, _ = inputs
    s = sum(1 << x for x in range(8) if (x & 1) == ((x >> 1) & 1))
    assert p & s == q & s and 0 < (p & s) < s
    # Freezing both loses two inputs and saves only one gate.
    assert deps[p & q].bit_count() == 2 and (p & q) & 1 == 0


if __name__ == "__main__":
    visit(inputs, ((1 << len(sections)) - 1,), 0, 0, 0)
    print(
        "prefixes, reused inputs or gates, failures without output condition, live tests",
        counts,
    )
    print("majority minima, zero or exactly one NOT", best)
    assert min(best) == best[0] == 4
    assert counts[1] and counts[2] and rules() == 3
    projection()
