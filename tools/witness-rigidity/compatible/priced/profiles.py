"""Direct finite checks of the list and marked-edge counts. Standard library only."""

from fractions import Fraction
from itertools import product


def words(n):
    return product(range(3), repeat=n)


def compare_rows(n, edges):
    """Enumerate both sides. A row is its set of extending columns."""
    right = [y for y in words(n) if all(y[i] != y[j] for i, j in edges)]
    at = [
        [sum(1 << k for k, y in enumerate(right) if y[i] == c) for c in range(3)]
        for i in range(n)
    ]
    seen = set()
    basis = {}
    recovered = 0
    for x in words(n):
        bits = (1 << len(right)) - 1
        for i, c in enumerate(x):
            bits &= ~at[i][c]
        if not bits:
            continue
        if all(
            bits & cols[d] for i, cols in enumerate(at) for d in range(3) if d != x[i]
        ):
            assert bits not in seen
            recovered += 1
        if bits in seen:
            continue
        seen.add(bits)
        while bits:
            pivot = bits.bit_length()
            if pivot not in basis:
                basis[pivot] = bits
                break
            bits ^= basis[pivot]
    return len(seen), len(right), len(basis), recovered


def direct(n, edges):
    """Enumerate extensions by column, without intersections of bit masks."""
    from collections import defaultdict

    rows = defaultdict(list)
    for y in words(n):
        if all(y[i] != y[j] for i, j in edges):
            for x in product(*[[(c + 1) % 3, (c + 2) % 3] for c in y]):
                rows[x].append(y)
    return len(set(tuple(ls) for ls in rows.values()))


def check_lists():
    """Compare closure with actual lists of extensions on every four-vertex graph."""
    from itertools import combinations

    pairs = list(combinations(range(4), 2))
    stats = [0, 0, 0]
    for mask in range(1 << len(pairs)):
        edges = [e for j, e in enumerate(pairs) if (mask >> j) & 1]
        proper = [y for y in words(4) if all(y[i] != y[j] for i, j in edges)]
        for x in words(4):
            allowed = [{0, 1, 2} - {c} for c in x]
            lits = [(i, c) for i in range(4) for c in allowed[i]]
            reach = {v: {v} for v in lits}
            for a, b in edges:
                for i, j in [(a, b), (b, a)]:
                    for c in allowed[i] & allowed[j]:
                        reach[i, c].add((j, 3 - c - x[j]))
            for u in lits:
                for v in lits:
                    if u in reach[v]:
                        reach[v].update(reach[u])
            safe = all((i, 3 - c - x[i]) not in reach[i, c] for i, c in lits)
            active = [y for y in proper if all(a != b for a, b in zip(x, y))]
            full = all({y[i] for y in active} == s for i, s in enumerate(allowed))
            assert full == safe
            stats[0 if full else 1 if active else 2] += 1
    assert min(stats) > 0
    return stats


def check_stars():
    """The central two edges are numbered 0,1. The third may be absent."""
    rates = set()
    for neighbor in words(3):
        for size in (2, 3):
            legal = {
                (c, bits)
                for c in range(3)
                for bits in product(range(2), repeat=3)
                if all(
                    not on or (i < size and neighbor[i] == c)
                    for i, on in enumerate(bits)
                )
            }
            marked = [(c, bits) for c, bits in legal if bits[:2] == (1, 1)]
            images = []
            for c, (_, _, k) in marked:
                images.extend((c, (a, b, k)) for a, b in product(range(2), repeat=2))
                images.append(((c + 1 + k) % 3, (0, 0, 0)))
            assert len(set(images)) == len(images) == 5 * len(marked)
            assert set(images) <= legal
            rates.add(Fraction(len(marked), len(legal)))
    assert rates == {0, Fraction(1, 5), Fraction(1, 6), Fraction(1, 7)}
    return sorted(map(str, rates))


def check_marks():
    """Every subgraph of a cube, grouped by the set of marked edges."""
    from itertools import combinations

    edges = [(i, j) for i, j in combinations(range(8), 2) if (i ^ j).bit_count() == 1]
    size = 1 << len(edges)
    mono = []
    for z in words(8):
        mono.append(sum(1 << k for k, (i, j) in enumerate(edges) if z[i] == z[j]))
    histogram = [0] * size
    for bits in mono:
        histogram[bits] += 1
    counts = histogram.copy()
    for j in range(len(edges)):
        for mask in range(size):
            if not (mask >> j) & 1:
                counts[mask] += counts[mask | (1 << j)]
    keys = [(s, h) for s, h in enumerate(histogram) if h]
    connected = []
    for bits in range(size):
        labels = list(range(8))
        for i, (a, b) in enumerate(edges):
            if (bits >> i) & 1:
                labels = [r if r != labels[b] else labels[a] for r in labels]
        assert counts[bits] == 3 ** len(set(labels))
        connected.append(
            sum(1 << j for j, (a, b) in enumerate(edges) if labels[a] == labels[b])
        )
    values = [
        sum(h * 2 ** (s & mask).bit_count() for s, h in keys) for mask in range(size)
    ]
    checks = 0
    for mask in range(size):
        related = [0] * len(edges)
        z = 0
        sub = mask
        while True:
            z += counts[sub]
            for j in range(len(edges)):
                if (connected[sub] >> j) & 1:
                    related[j] += counts[sub]
            if not sub:
                break
            sub = (sub - 1) & mask
        assert z == values[mask]
        for j, c in enumerate(related):
            if not (mask >> j) & 1:
                assert 3 * values[mask | (1 << j)] == 4 * z + 2 * c
                checks += 1
    return checks, values[-1]


def finite_rate():
    m, t = 200, 30
    r = Fraction(299, 300)
    err = Fraction(4, 5) ** t
    assert 3 * 2**m * (m + 1) * 3 * Fraction(2, 3) ** (2 * m + 1) <= (1 - r) * r ** (
        2 * m
    )
    # Two roots and three subdivision vertices per ten total vertices.
    base = (3 * r) ** 5 / (3**2 * (Fraction(4, 3) + 3 * err) ** 3)
    assert base > Fraction(127, 100) ** 10
    return float(base) ** 0.1


def main():
    print("full, partial, empty", *check_lists())
    print("two marked spokes", *check_stars())
    print("cube insertions and partition count", *check_marks())
    print("finite rate", finite_rate())
    chords = [(0, 4), (2, 7), (5, 9)]
    for n, extra in [(1, []), (3, []), (10, chords), (12, chords + [(8, 11)])]:
        edges = ([(i, (i + 1) % n) for i in range(n)] if n > 1 else []) + extra
        d, y, r, f = compare_rows(n, edges)
        assert direct(n, edges) == d
        print("right vertices, rows, columns, binary rank, full", n, d, y, r, f)
        if n == 12:
            assert (d, y, r, f) == (235467, 852, 852, 49254)
        if n == 10:
            assert (d, y, r, f) == (31704, 300, 300, 8070)
            assert d**3 > 2 ** (2 * n) * y**3
        if n == 1:
            assert (d, y, r) == (3, 3, 2)


if __name__ == "__main__":
    main()
