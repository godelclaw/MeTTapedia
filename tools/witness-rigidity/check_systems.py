"""Search for failures of the single-check theorem strictly below 3/2.

Run with Python 3.10+ and no dependencies. Zero columns are free bits.
Row operations put a column basis first as the identity. Input complementation
normalizes the last nonzero entry of each remaining column to 1, translating
the target. Enumerate multisets of remaining columns and all targets. Different
choices of basis can represent equivalent systems, so these counts are cases,
not isomorphism classes.
"""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from math import comb


def core_size(solutions, n, u):
    """Recognize the proposed form without knowing the matrix or its rank."""
    mask = (1 << len(solutions)) - 1
    blocks = Counter()
    for i in range(n):
        column = sum(((x >> i) & 1) << j for j, x in enumerate(solutions))
        if column in (0, mask):
            continue
        blocks[min(column, mask ^ column)] += 1
    if len(blocks) != u or any(v % 2 != 1 for v in blocks.values()):
        return None
    cols = list(blocks)
    compressed = {sum(((b >> j) & 1) << i for i, b in enumerate(cols))
                  for j in range(len(solutions))}
    if len(compressed) != len(solutions):
        raise AssertionError("A distinction was lost")
    core = [i for i in range(len(cols))
            if any((x ^ (1 << i)) not in compressed for x in compressed)]
    k = len(core)
    if k < 4:
        return None
    projected = {sum(((x >> i) & 1) << j for j, i in enumerate(core))
                 for x in compressed}
    if len(projected) << (u - k) != len(solutions):
        return None
    # The last solution is normalized to zero. A two-bit change from
    # it works exactly when the two unknown coefficients are opposite.
    neg = sum(1 << i for i in range(1, k) if (1 | (1 << i)) in projected)
    a = neg.bit_count() % 3
    if not (0 in projected and (k > 4 or a != 2)):
        return None
    if any((y ^ neg).bit_count() % 3 != a for y in projected):
        return None
    if sum(comb(k, j) for j in range(a, k+1, 3)) != len(projected):
        return None
    return k


def normalized(r, n, include_zero=False):
    """Yield the nonempty target fibres for each normalized matrix."""
    basis = [3**i for i in range(r)]
    columns = [3**i + j for i in range(r) for j in range(3**i)]

    def add(a, b):
        return sum(p * ((a // p + b // p) % 3) for p in basis)

    if include_zero:
        columns.append(0)
    used = columns if n > r else basis
    table = {b: [add(a, b) for a in range(3**r)] for b in used}
    for rest in combinations_with_replacement(columns, n-r):
        values = [0]
        for v in basis + list(rest):
            values += [table[v][a] for a in values]
        groups = defaultdict(list)
        for i, t in enumerate(values):
            groups[t].append(i)
        yield rest, groups


def probe(r, n):
    minimum = 1 << (n - 2*r)
    seen = Counter()
    cases = 0
    for rest, groups in normalized(r, n):
        cases += 3**r
        for t, solutions in groups.items():
            w = len(solutions)
            if w < minimum or (minimum < w and 4*w < 5*minimum):
                raise AssertionError((r, n, rest, t, w))
            if w == minimum or 2*w >= 3*minimum:
                continue
            k = core_size(solutions, n, n-2*r+2)
            if not k or (4*w == 5*minimum and k > 5):
                raise AssertionError((r, n, rest, t, solutions))
            seen[4*w == 5*minimum, k] += 1
    return cases, seen


def main():
    total, both = 0, Counter()
    print('rank n cases thin second_four second_five')
    for r, upper in [(1, 10), (2, 12), (3, 10)]:
        for n in range(2*r+2, upper+1):
            cases, counts = probe(r, n)
            total += cases
            both.update(counts)
            print(r, n, cases, sum(counts.values()), counts[True, 4], counts[True, 5])
    print("System and target cases", total)
    print("In the open interval", sum(both.values()))
    print("At second weight", both[True, 4], "four", both[True, 5], "five")
    print("Above second weight by arity", {k: both[False, k] for second, k in sorted(both) if not second})


if __name__ == "__main__":
    main()
