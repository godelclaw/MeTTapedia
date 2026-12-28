"""Threshold controls by counting drops on chains of Boolean inputs."""

from itertools import combinations_with_replacement, product


def predecessors(point):
    for i, x in enumerate(point):
        for j in range(3):
            if x & 1 << j:
                yield point[:i] + (x ^ (1 << j),) + point[i + 1 :]


def dag(m, labelled):
    # Decreasing one bit strictly lowers the sorted tuple, so lexicographic
    # order is topological. Equal copies have the same continuation options.
    rows = list(
        product(range(8), repeat=m)
        if labelled
        else combinations_with_replacement(range(8), m)
    )
    index = {p: i for i, p in enumerate(rows)}
    prev = [
        {index[q if labelled else tuple(sorted(q))] for q in predecessors(p)}
        for p in rows
    ]
    return rows, prev


def depth(prev, counts, t):
    yes = [v >= t for v in counts]
    high = [0] * len(yes)
    for i, parents in enumerate(prev):
        high[i] = max((high[j] + int(yes[j] > yes[i]) for j in parents), default=0)
    return high[-1]


def tests(m, labelled=False):
    rows, prev = dag(m, labelled)
    result = []
    for mask in range(128, 256, 2):
        counts = [sum(mask >> x & 1 for x in p) for p in rows]
        result.append(tuple(depth(prev, counts, t) for t in range(1, m + 1)))
    return result


def reachability():
    # The low bit is the first coordinate.
    A = [0, 2, 0, 0, 1, 2, 2, 2]
    B = [0, 1, 0, 0, 1, 1, 1, 1]

    def essential(values, t):
        return all(
            any(values[x] < t <= values[x ^ (1 << j)] for x in range(8))
            for j in range(3)
        )

    rows, prev = dag(1, True)
    for table in (A, B):
        for t in range(1, max(table) + 1):
            assert essential(table, t) and depth(prev, table, t) == 1
    assert A[3] == 0 and all(A[x] != 1 for x in range(8) if x & 3 == 3)
    rows, prev = dag(2, True)
    scores = [A[x] + B[y] for x, y in rows]
    phases = [int(x & 3 == 3 or bool(x & 4 and y & 2)) for x, y in rows]
    for i, parents in enumerate(prev):
        x, y = rows[i]
        test = (x & 4 and (x & 3 or y & 4)) or (
            not phases[i] and (x & 1 or (x & 4 and y & 1))
        )
        assert bool(test) == (scores[i] >= 2)
        for j in parents:
            assert phases[j] <= phases[i]
            if phases[j] == phases[i]:
                assert not scores[i] < 2 <= scores[j]
    return [depth(prev, scores, t) for t in [1, 2, 3]]


if __name__ == "__main__":
    base = tests(1)
    for m in range(1, 8):
        trial = tests(m)
        if m <= 3:
            assert trial == tests(m, True)
        assert trial == [(m * d,) * m for (d,) in base]
    print("seed tables", len(base), "with one drop", sum(d for (d,) in base))
    example = reachability()
    print("sum thresholds when a score cannot rise by one", example)
    assert example == [2, 1, 2]
