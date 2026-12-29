"""Exhaustive truth tables and rectangle closures for small shared DAGs."""

from collections import defaultdict
from random import Random


def circuit(rng, n):
    full = (1 << n) - 1
    gates = [("bit", 1 << i, bit) for i in range(n) for bit in (0, 1)]
    for _ in range(24):
        a = rng.randrange(len(gates))
        allowed = [i for i, g in enumerate(gates) if g[1] & gates[a][1] == 0]
        if allowed and rng.randrange(3):
            b = rng.choice(allowed)
            gates.append(("and", gates[a][1] | gates[b][1], a, b))
        else:
            b = rng.randrange(len(gates))
            extra = rng.getrandbits(n) & rng.getrandbits(n)
            gates.append(("or", gates[a][1] | gates[b][1] | extra, a, b))
    # A shared disjunct that can skip almost the entire scope.
    gates.append(("or", full, len(gates) - 1, rng.randrange(2*n)))
    return gates


def evaluate(gates, x):
    result = []
    for kind, scope, *args in gates:
        if kind == "bit":
            result.append(bool(x & scope) == args[0])
        else:
            op = all if kind == "and" else any
            result.append(op(result[i] for i in args))
    return result


def trace(gates, yes, g, s):
    kind, scope, *args = gates[g]
    assert yes[g]
    q = g
    steps, paid = [], 0
    if kind == "or":
        q = next(a for a in args if yes[a])
        steps, paid = trace(gates, yes, q, s)
    if kind == "and":
        for a in args:
            more, covered = trace(gates, yes, a, s)
            assert not paid & covered
            paid |= covered
            steps.extend(more)
    if (scope & ~paid).bit_count() > s:
        steps.append((g, q))
        paid = scope
    assert (s + 1) * len(steps) <= paid.bit_count()
    return steps, paid


def check(gates, n, s):
    root = len(gates) - 1
    words = range(1 << n)
    table = [evaluate(gates, x) for x in words]
    records = defaultdict(list)
    for x, values in enumerate(table):
        if values[root]:
            steps, _ = trace(gates, values, root, s)
            records[tuple(steps)].append(x)
    skipped = checks = 0
    for steps, donors in records.items():
        covered = 0
        parts = []
        for g, q in (*steps, (root, root)):
            block = gates[q][1] & ~covered
            assert block.bit_count() <= 2*s
            assert all(not block & b for b in parts)
            covered |= gates[g][1]
            parts.append(block)
        skipped += (sum(parts) != (1 << n) - 1)
        # Allow skipped bits to be arbitrary, including values absent from the class.
        allowed = [{x & part for x in donors} for part in parts]
        for z in words:
            if all(z & mask in a for mask, a in zip(parts, allowed)):
                checks += 1
                assert table[z][root]
    return len(records), skipped, checks


def main():
    rng = Random(5407)
    total = jumps = hybrids = 0
    for _ in range(200):
        dag = circuit(rng, 7)
        for s in (1, 2, 3):
            a, b, c = check(dag, 7, s)
            total += a
            jumps += b
            hybrids += c
    assert jumps > 0
    # Without disjointness the second list may consume no fresh support.
    # (a or b) and (b or c) accepts 010 and 101, but not their splice 100.
    assert (2 & 3 and 2 & 6) and (5 & 3 and 5 & 6)
    assert not (4 & 3 and 4 & 6)
    print(total, "records,", jumps, "with free sites,", hybrids, "assemblies")


if __name__ == "__main__":
    main()
