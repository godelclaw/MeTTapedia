"""Arithmetic, proof sharing and crossed private input checks."""

from itertools import product, permutations, combinations


def arithmetic():
    # Test positive divisors and signed data using exact integers.
    n = 0
    for d, c, u in product(range(1, 14), range(-40, 41), range(-22, 23)):
        assert (-((-c) // d) <= u) == (c <= u * d)
        n += 1
    # Without divisibility, dividing each coefficient downward is unsound.
    assert 3 * 1 + 3 * 1 >= 6 and (3 // 2) * 1 + (3 // 2) * 1 < 3
    return n


def single(f):
    rows = [{b for a, b in f if a == x} for x in range(2)]
    return rows[0] <= rows[1] or rows[1] <= rows[0]


def example():
    # Four constraints, one per forbidden pair. Here bad regions are used.
    cells = set(product(range(2), repeat=2))
    source = [{a} for a in sorted(cells)]
    proof = list(source)
    # Line 4 is used twice. Lines 5 and 6 have overlapping bad regions.
    for j, k in [(0, 1), (4, 2), (4, 3), (5, 6)]:
        proof.append(proof[j] | proof[k])
    assert proof[-1] == cells and all(single(f) for f in proof)
    for n in range(len(proof)):
        for t in range(n + 1):
            # Sweep a cut from t back to the inputs.
            parents = [(0, 1), (4, 2), (4, 3), (5, 6)]
            live = {n}
            for i in reversed(range(max(4, t), n + 1)):
                if i in live:
                    live = (live - {i}) | set(parents[i - 4])
            assert len(live) <= 1 + max(0, n + 1 - max(t, 4))
            assert proof[n] <= set().union(*(proof[j] for j in live))
    assert not single(source[0] | source[3])
    return len(proof)


def tiles(k):
    labels = list(product(range(k), repeat=2))
    rows = list(permutations(range(k)))
    columns = list(range(2 * k))
    board = set(product(rows, columns))
    masks = []
    for i, j in labels:
        masks.append({(p, c) for p in rows if p[i] == j for c in (i, k + j)})
    assert sum(map(len, masks)) == len(board) and set.union(*masks) == board

    def nested(r):
        table = {p: set() for p in rows}
        for p, c in r:
            table[p].add(c)
        order = sorted(table.values(), key=len)
        return all(a <= b for a, b in zip(order, order[1:]))

    permitted = sum(nested(a | b) for a, b in combinations(masks, 2))
    assert bool(permitted) == (k == 2)
    if k >= 3:
        for a, b in combinations(masks, 2):
            assert any(
                (p, d) not in a | b and (q, c) not in a | b
                for (p, c) in a
                for (q, d) in b
            )
    # Upper certificate. Collect one column at a time, then their union.
    bad = list(masks)

    def join(j, l, result):
        assert result <= bad[j] | bad[l] and nested(result)
        bad.append(result)
        return len(bad) - 1

    roots = []
    for c in columns:
        incident = [i for i, f in enumerate(masks) if any(v == c for _, v in f)]
        j = incident[0]
        for l in incident[1:]:
            j = join(j, l, {p for p in bad[j] | bad[l] if p[1] == c})
        roots.append(j)
    j = roots[0]
    for l in roots[1:]:
        j = join(j, l, bad[j] | bad[l])
    assert bad[j] == board and len(bad) == 3 * k * k - 1
    print(k, len(board), len(masks), permitted, len(bad))


if __name__ == "__main__":
    print("Signed division checks", arithmetic())
    print("Lines with reuse", example())
    for k in range(2, 7):
        tiles(k)
