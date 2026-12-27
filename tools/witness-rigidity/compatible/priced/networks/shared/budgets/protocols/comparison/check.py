"""Cross-check small Boolean maps by comparing all their row neighbourhoods."""

from itertools import product, combinations


def cuts(m):
    # Test all signed integer coefficient vectors of norm at most two
    # in the sup norm. Each realized score supplies one level.
    alphabet = range(1 << m)
    small = set()
    all_cuts = set()
    for weights in product(range(-2, 3), repeat=m):
        values = [
            sum(w * ((v >> i) & 1) for i, w in enumerate(weights)) for v in alphabet
        ]
        for c in set(values) | {max(values) + 1}:
            mask = sum(1 << v for v in alphabet if values[v] >= c)
            all_cuts.add(mask)
            if sum(w != 0 for w in weights) <= 2:
                small.add(mask)
    lit = [
        sum(1 << v for v in alphabet if ((v >> i) & 1) == b)
        for i in range(m)
        for b in range(2)
    ]
    probes = {p & (q | r) for p, q, r in product(lit, repeat=3)}
    assert probes <= all_cuts
    return all_cuts, small, probes


def row_order(f, n, c):
    rows = [
        sum(((c >> v) & 1) << i for i, v in enumerate(f[j : j + n]))
        for j in range(0, n * n, n)
    ]
    rows.sort(key=int.bit_count)
    return all(a & b == a for a, b in zip(rows, rows[1:]))


def count(n, m):
    points = range(1 << m)
    lines, pairs, probes = cuts(m)
    masks = list(1 << i for i in range(m))
    totals = [0] * 5

    def square(a, b, c, d):
        return (
            a == c
            or a == d
            or b == c
            or b == d
            or all(
                bool(a & i) + bool(b & i) == bool(c & i) + bool(d & i) for i in masks
            )
        )

    cells = [
        (x * n + y, z * n + w, x * n + w, z * n + y)
        for (x, z), (y, w) in product(combinations(range(n), 2), repeat=2)
    ]
    local = {t * n for t in product(range(2), repeat=n)}
    local |= {
        tuple(t[i // n] for i in range(n * n)) for t in product(range(2), repeat=n)
    }

    def is_local(f):
        return all(tuple(int(bool(v & i)) for v in f) in local for i in masks)

    # Quotient maps by a single global XOR translation of the outputs.
    # This preserves every test class and all row inclusion relations.
    for tail in product(points, repeat=n * n - 1):
        f = (0,) + tail
        ok = all(square(f[a], f[b], f[c], f[d]) for a, b, c, d in cells)
        tested = all(row_order(f, n, c) for c in probes)
        affine = all(row_order(f, n, c) for c in lines)
        assert affine == ok == tested
        sep = all(
            len(set(f[j * n : j * n + n])) == len(set(f[j::n])) == n for j in range(n)
        )
        loc = is_local(f)
        assert not loc or ok
        if sep:
            assert loc == ok
        gap = not ok and all(row_order(f, n, c) for c in pairs)
        for i, b in enumerate((True, ok, loc, ok and sep, gap)):
            totals[i] += b * (1 << m)
    print(n, m, len(lines), len(probes), totals)
    return totals


def main():
    for m in range(1, 4):
        t = count(2, m)
        assert (t[-1] != 0) == (m == 3)
    count(3, 2)
    # Coordinates are x, y and their conjunction, in that order.
    example = (0, 2, 1, 7)
    lines, pairs, probes = cuts(3)
    assert all(row_order(example, 2, c) for c in pairs)
    obstruction = sum(1 << i for i in (1, 2, 3))
    assert obstruction in probes and obstruction in lines
    assert not row_order(example, 2, obstruction)


if __name__ == "__main__":
    main()
