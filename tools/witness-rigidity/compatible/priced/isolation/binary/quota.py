"""Direct tests for noninjective observations and distinct-output quotas."""

from itertools import product


def exposure(rows, observe, column, r):
    # Return the possible designated words. Count outputs after deduplication.
    result = set()
    for block in set(rows):
        members = {i for i, t in enumerate(rows)
                   if t == block and observe[i] in column}
        if len({observe[i] for i in members}) <= r:
            result.update(members)
    return result


def partitions(rows=()):
    if len(rows) == 4:
        yield rows
        return
    for block in range(max(rows, default=-1) + 2):
        yield from partitions(rows + (block,))


def main():
    checks = strict = 0
    for observe in product(range(3), repeat=4):
        for mask in range(8):
            column = {i for i in range(3) if mask >> i & 1}
            b = max((observe.count(i) for i in column), default=0)
            for rows in partitions():
                for r in range(4):
                    bad = exposure(rows, observe, column, r)
                    assert len(bad) <= b*r*len(set(rows))
                    strict += len(bad) > r*len(set(rows))
                    checks += 1
    assert strict > 0
    print(checks, "partition tests,", strict, "violations without multiplicity")
    # K columns, each allowing r different symbols with b preimages per symbol.
    # Every center is exposed at equality in the budget for a single bad cell.
    for k, b, r in product(range(1, 5), repeat=3):
        n = k*b*r
        union = set()
        for j in range(k):
            # Each column can use its own observation map.
            view = tuple((i//b - j*r) % (k*r) for i in range(n))
            bad = exposure((0,)*n, view, set(range(r)), r)
            assert len(bad) == b*r and union.isdisjoint(bad)
            union.update(bad)
        assert len(union) == n
    print("64 sharp unrestricted partition examples")


if __name__ == "__main__":
    main()
