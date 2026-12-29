"""Check both signs of a two-index selector on every graph of order five."""

from itertools import combinations


def success(witnesses, columns=({0, 1}, {1})):
    return {i for i, col in enumerate(columns) if len(col & witnesses) == 1}


def main():
    for s in ({0}, {1}, {0, 1}):
        assert success(s)
    pairs = list(combinations(range(5), 2))
    legal = illegal = 0
    for m in range(1 << len(pairs)):
        edges = [e for k, e in enumerate(pairs) if m >> k & 1]
        arcs = edges + [(j, i) for i, j in edges]
        for x in range(32):
            chosen = {i for i in range(5) if x >> i & 1}
            independent = not set(combinations(sorted(chosen), 2)).intersection(edges)
            literals = [(x >> j) & 1 for j in range(5)]
            gates = [literals[i] & literals[j] for i, j in arcs]
            answers = [True, any(gates)]
            assert success({i for i, v in enumerate(answers) if v}) == {1 - independent}
            assert answers[1] != independent
            legal += independent
            illegal += not independent
    print(legal, "first-index cases,", illegal, "second-index cases")


if __name__ == "__main__":
    main()
