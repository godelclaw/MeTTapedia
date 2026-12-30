"""Publicly chosen sites and masking levels on relabelled minimum tests."""

from itertools import combinations, product
from math import comb

N, D = 71, 24
GRID = ((70, 1, 60), (7, 16, 65), (51, 54, 26))


def columns(step, word):
    cols = [0] * N
    k = 0
    for i, b in enumerate(word):
        for center, entries in [(30*b, GRID), (30*(1-b), zip(*GRID))]:
            for triple in entries:
                for j in (center, *triple):
                    cols[(i + step*j) % N] |= 1 << k
                k += 1
    assert 4*k == N*D and all(c.bit_count() == D for c in cols)
    return cols


def table(cols):
    return tuple(tuple((c & d).bit_count() for d in cols) for c in cols)


def choose(t):
    # The selector reads the labelled matrix, without the naming permutation.
    sites = [0]
    for _ in range(2):
        sites.append(min(j for j, v in enumerate(t[sites[-1]]) if v == 2 and j not in sites))
    return [(i, 1 + t[i][sites[(k+1) % 3]]) for k, i in enumerate(sites)]


def visible(cols, i, budget):
    # Directly enumerate the masks. Duplicate single-row masks can be merged.
    targets = {c & cols[i] for j, c in enumerate(cols) if j != i}
    assert len(targets) >= budget
    if budget == 1:
        return D - max(t.bit_count() for t in targets)
    if budget == 2:
        return D - max((a | b).bit_count() for a, b in combinations(targets, 2))
    assert budget == 3
    return D - max((a | b | c).bit_count() for a, b, c in combinations(targets, 3))


def check():
    panels = set()
    for step in (1, 2, 5, 23, 40):
        public = table(columns(step, [0]*N))
        assert all(public[i][j] == 1 + ((i-j) % N in {step, N-step})
                   for i, j in combinations(range(N), 2))
        panel = choose(public)
        assert [t for _, t in panel] == [3, 3, 2]
        panels.add(tuple(panel))
        answers, duplicates, singles = set(), set(), set()
        for word in product((0, 1), repeat=3):
            values = [(i + sum(word)) % 2 for i in range(N)]
            for (i, _), b in zip(panel, word):
                values[i] = b
            cols = columns(step, values)
            assert table(cols) == public
            v = tuple(visible(cols, i, t) for i, t in panel)
            assert v == tuple(D-1-t-b for (_, t), b in zip(panel, word))
            answers.add(v)
            duplicates.add((visible(cols, 0, 2), visible(cols, 0, 3)))
            singles.add(visible(cols, 0, 1))
        assert len(answers) == 8 and len(duplicates) == 2 and singles == {D-2}
        balls = [{y for y in answers if sum(a != b for a, b in zip(x, y)) <= 1}
                 for x in answers]
        assert all(len(b) == sum(comb(3, j) for j in range(2)) for b in balls)
        assert max(len(a | b) for a, b in combinations(balls, 2)) == len(answers)
    assert len(panels) == 5
    print(len(panels), "distinct panels, 8 responses each, 2 when repeating one site")


if __name__ == "__main__":
    check()
