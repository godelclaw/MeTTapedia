"""Direct price comparisons and formal exchange identities on the Boolean cube."""

from itertools import product, combinations_with_replacement
from collections import Counter


def below(x, y):
    return (x & y) == x


def ordered(t):
    return all(below(x, y) for x, y in zip(t, t[1:]))


def sorted_outcome(t):
    out = [0] * len(t)
    for bit in (1, 2, 4):
        for j, b in enumerate(sorted(x & bit for x in t)):
            out[j] |= b
    return tuple(out)


def check_identity(r, t, z):
    # Compare formal coefficients on *all* legal prices, without choosing one.
    chain = set(t)
    for x in r:
        if all(below(x, a) or below(a, x) for a in chain):
            chain.add(x)
    chain = sorted(chain)
    assert ordered(chain)
    assert below(chain[0], z) and below(z, chain[-1])
    unary = Counter([chain[0]])
    debt = Counter()
    for a, b in zip(chain, chain[1:]):
        i = (a ^ b) & -(a ^ b)
        v = z & b
        assert (a | v) == (b if z & i else a)
        if z & i:
            unary[b] += 1
            unary[a] -= 1
        if not (below(a, v) or below(v, a)):
            assert a in r and v in r and z not in t
            debt.update([a, v])
            debt.subtract([a & v, a | v])
    unary.update(debt)
    assert unary == Counter([z])


def check(r):
    pairs = [
        (x, y, x & y, x | y)
        for x, y in combinations_with_replacement(r, 2)
        if not below(x, y)
    ]
    if not all(u in r and v in r for _, _, u, v in pairs):
        return None
    examples = [(t, sorted_outcome(t)) for t in combinations_with_replacement(r, 3)]
    traces = set(s for _, s in examples)
    for s in traces:
        for z in r:
            check_identity(r, s, z)
    passed = equal = nonincreasing = 0
    for values in product((-1, 0, 1), repeat=len(r)):
        p = dict(zip(r, values))
        gaps = [p[x] + p[y] - p[u] - p[v] for x, y, u, v in pairs]
        # Test all 3-sample laws separately from the 2-sample criterion.
        same = True
        improves = True
        for t, s in examples:
            delta = sum(p[x] for x in t) - sum(p[x] for x in s)
            if delta < 0:
                improves = False
            if delta:
                same = False
            if not improves:
                break
        assert same == (not any(gaps))
        assert improves == all(x >= 0 for x in gaps)
        passed += 1
        equal += same
        nonincreasing += improves
    return (passed, equal, nonincreasing, len(traces) * len(r))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are needed.")
    out = []
    for mask in range(256):
        result = check(tuple(i for i in range(8) if mask >> i & 1))
        if result is not None:
            out.append(result)
    print(len(out), "sublattices")
    for name, xs in zip(
        (
            "signed price tables",
            "preserved",
            "nonincreasing",
            "formal vector identities",
        ),
        zip(*out),
    ):
        print(sum(xs), name)
