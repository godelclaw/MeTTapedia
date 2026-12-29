"""Independently parse small formulas with partial labels and edited affine cells."""
from itertools import product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from formulas import bit, evaluate, join, meet, neg, parity, variable


def fold(entries, initial, combine):
    f = bit(initial)
    for e in entries:
        f = combine(f, e)
    return f


def eq(y):
    return fold((variable(i) if y >> i & 1 else neg(variable(i)) for i in range(3)), 1, meet)


def raw(seed, y):
    p, q, rows = seed
    cell = affine(p, y) + 2 * affine(q, y)
    return sum(affine(r, y) << i for i, r in enumerate(rows[cell]))


def affine(r, y):
    return (r & 1) ^ ((r >> 1 & y).bit_count() & 1)


def literal(r, b):
    f = parity([i for i in range(3) if r >> (i+1) & 1])
    return f if b ^ (r & 1) else neg(f)


def test(a, seed, labels):
    p, q, rows = seed
    pieces = []
    for c, row in enumerate(rows):
        cell = meet(literal(p, c & 1), literal(q, c >> 1))
        value = fold((literal(r, a >> i & 1) for i, r in enumerate(row)), 1, meet)
        pieces.append(meet(cell, value))
    match = fold(pieces, 0, join)
    add = fold((eq(y) for y in range(8) if labels[y] == a and raw(seed, y) != a), 0, join)
    drop = fold((eq(y) for y in range(8) if labels[y] != a and raw(seed, y) == a), 0, join)
    return join(add, meet(match, neg(drop)))


def parse(edges, f, d, seed, labels):
    tests = [test(a, seed, labels) for a in range(len(edges))]
    rows = [fold((p for p, e in zip(tests, edges) if e >> i & 1), 0, join) for i in range(4)]
    reference = []
    results = 0
    for x in range(16):
        guard = fold((join(bit(x >> i & 1), neg(row)) for i, row in enumerate(rows)), 1, meet)
        word = join(eq(d), meet(fold(rows, 0, join), guard))
        if not reference:
            reference = word
        assert len(word) == len(reference)
        assert sum((u ^ v).bit_count() for u, v in zip(word, reference)) == x.bit_count()
        models = 0
        for y in range(8):
            expect = y == d or (labels[y] is not None and x & edges[labels[y]] == edges[labels[y]])
            assert bool(evaluate(word, y)) == expect
            models |= expect << y
        assert models >> d & 1
        legal = all(x & e != e for e in edges)
        assert not legal or models.bit_count() == 1
        if any(s >> d & 1 for s in f):
            assert (models.bit_count() == 1) == legal
        ok = [s for s in f if (models & s).bit_count() == 1]
        assert all(bool(s >> d & 1) == legal for s in ok)
        results += len(ok)
    return results


def assign(f, q):
    # With just two incident columns, first use their intersection.
    for d in range(8):
        cols = [{y for y in range(8) if y != d and s >> y & 1} for s in f if s >> d & 1]
        if any(len(s) < q for s in cols):
            continue
        labels = [None] * 8
        common = set.intersection(*cols) if cols else set()
        for a, y in zip(range(q), sorted(common)):
            labels[y] = a
        for s in cols:
            for a, y in zip(range(len(common), q), sorted(s - common)):
                labels[y] = a
        assert all(set(range(q)) <= {labels[y] for y in s} for s in cols)
        return d, labels
    return None


if __name__ == "__main__":
    rng = Random(134)
    def seed():
        return rng.randrange(16), rng.randrange(16), [
            [rng.randrange(16) for _ in range(3)] for _ in range(4)]

    failure = sampled = count = 0
    sample = set(rng.sample(range(65536), 32))
    for i, f in enumerate(product(range(256), repeat=2)):
        a = assign(f, 3)
        assert a is not None
        failure += assign(f, 4) is None
        if i in sample:
            sampled += 1
            d, labels = a
            count += parse([3, 6, 12], f, d, seed(), labels)
    assert failure == 70
    # A list with an answer on every input in this particular template.
    labels = [None, 0, 1, 0, None, 1, None, None]
    for _ in range(12):
        assert parse([3, 12], (255, 2, 4), 0, seed(), labels) == 17
    print(i+1, "lists,", failure, "blocked at equality,", (sampled+12)*128,
          "prefix evaluations,", count+12*17, "successful index instances")
