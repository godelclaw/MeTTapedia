"""Audit one explicit graph under every split and truth assignment."""

from itertools import combinations, permutations

CLAUSES = (
    (1,),
    (-2, 3),
    (1, -2, 3, -4),
    (-1, 2, -3, 4, 5),
    (1, 1, -1, 4, 5),
    (2, -4, -1, 3, -2, -5),
)
VARIABLES = 5
F, T, B = 0, 1, 2


def reads(c):
    return c + c[:-2] if len(c) >= 4 else c


def visible(l, side):
    return bool(side & (1 << (abs(l) - 1)))


def diagram():
    vertices = [("colour", j) for j in (F, T, B)]
    edges = [(u, v, None) for u, v in combinations(vertices, 2)]
    for i in range(1, VARIABLES + 1):
        vertices.extend((i, -i))
        edges.extend(
            [(i, -i, None), (i, ("colour", B), None), (-i, ("colour", B), None)]
        )
    for h, c in enumerate(CLAUSES):
        prev = c[0]
        for j, q in enumerate(reads(c)[1:]):
            a, b, w = [(h, j, r) for r in range(3)]
            vertices.extend((a, b, w))
            edges.extend(
                (u, v, h)
                for u, v in [
                    (a, b),
                    (a, w),
                    (b, w),
                    (a, prev),
                    (b, q),
                    (w, ("colour", B)),
                ]
            )
            prev = w
        edges.append((prev, ("colour", F), h))
    assert len(set(vertices)) == len(vertices)
    assert len(vertices) == 3 + 2 * VARIABLES + sum(
        3 * (len(reads(c)) - 1) for c in CLAUSES
    )
    assert len(edges) == 3 + 3 * VARIABLES + sum(
        6 * (len(reads(c)) - 1) + 1 for c in CLAUSES
    )
    return vertices, edges


def colours(side, z):
    result = {("colour", j): j for j in (F, T, B)}
    for i in range(1, VARIABLES + 1):
        result[i] = int(visible(i, z))
        result[-i] = 1 - result[i]
    for h, c in enumerate(CLAUSES):
        s = reads(c)
        # Keep one occurrence per position, choosing the side of
        # the penultimate literal first, then the opposite side.
        first = visible(c[-2] if len(c) > 1 else c[0], side)
        early = [i for i, l in enumerate(c) if visible(l, side) == first]
        late = [
            i + len(c) if i < len(c) - 2 else i
            for i, l in enumerate(c)
            if visible(l, side) != first
        ]
        late.sort()
        assert early and max(early) < min(late, default=len(s))
        assert sorted(s[i] for i in early + late) == sorted(c)
        p = result[s[0]]
        for j, q in enumerate(s[1:], 1):
            # For a switch the incoming truth is known if the second
            # party is silent on a satisfying input.
            if j == early[0]:
                a, b, out = B, 1 - result[q], result[q]
            elif j in late and j == late[0]:
                if any(result[s[i]] for i in late):
                    a, b, out = B, 1 - result[q], result[q]
                else:
                    a, b, out = F, B, T
            elif j in early + late and result[q]:
                a, b, out = B, F, T
            else:
                a, b, out = 1 - p, B, p
            for r, t in enumerate((a, b, out)):
                result[h, j - 1, r] = t
            p = out
    return result


def main():
    vertices, edges = diagram()
    size = 1 << VARIABLES
    checked = 0
    for side in range(size):
        table = [colours(side, z) for z in range(size)]
        for row in table:
            assert set(row) == set(vertices)
            failed = {i for u, v, i in edges if row[u] == row[v]}
            false = {i for i, c in enumerate(CLAUSES) if not any(row[l] for l in c)}
            assert failed == false
            for perm in permutations((F, T, B)):
                assert {
                    i for u, v, i in edges if perm[row[u]] == perm[row[v]]
                } == failed
            checked += 1
        for v in vertices:
            assert any(
                all(row[v] == table[z & mask][v] for z, row in enumerate(table))
                for mask in (side, (size - 1) ^ side)
            )
        # Signed tests of the complete one-hot vector, including
        # negative coefficients and a nonzero constant term.
        for seed in range(19):
            values = [
                -17
                + sum(
                    (37 * j + 13 * row[v] + j * row[v] * seed) % 23 - 11
                    for j, v in enumerate(vertices)
                )
                for row in table
            ]
            for z, score in enumerate(values):
                assert score == values[z & side] + values[z & ~side] - values[0]
    print(len(vertices), len(edges), checked, 19 * checked)


if __name__ == "__main__":
    main()
