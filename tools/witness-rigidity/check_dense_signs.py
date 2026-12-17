"""Check the two sign thresholds and the four-point certificates."""
from collections import Counter
from itertools import combinations, product
from random import Random

from check_sign_code import direct
from sign_code import Extension, Obstruction, synthesise


def affine(n, points, mask):
    return tuple(((mask & x).bit_count() ^ (mask >> n)) & 1 for x in points)


def check(n, points, bits, possible):
    table = {x: 1 - 2*t for x, t in zip(points, bits)}
    result = synthesise(n, table)
    if possible:
        assert isinstance(result, Extension)
        for x in points:
            assert (-1)**result.word(n, x).bit_count() == table[x]
        return
    assert isinstance(result, Obstruction)
    x, y, z, t = result.points
    assert len(set(result.points)) == 4 and x ^ y == z ^ t
    assert table[x]*table[y]*table[z]*table[t] == -1


def dense_four():
    rng = Random(5014)
    counts = Counter()
    for size in range(12, 17):
        for points in combinations(range(16), size):
            # Directly enumerate every ternary affine reading, including
            # those undefined off the given set. Compare the binary span.
            columns = {affine(4, points, mask) for mask in range(32)}
            assert len(columns) == 32
            assert direct(4, points) <= columns
            counts["supports"] += 1
            cases = list(sorted(columns))
            cases.extend(tuple(int(i == j) for j in range(size)) for i in range(size))
            cases.extend(tuple(rng.randrange(2) for _ in points) for _ in range(8))
            for bits in cases:
                ok = bits in columns
                check(4, points, bits, ok)
                counts["realized" if ok else "obstructed"] += 1
    return counts


def threshold():
    table = {x: x.bit_count() % 3 for x in range(16) if x.bit_count() % 3}
    assert len(table) == 11
    out = synthesise(4, table)
    assert isinstance(out, Extension)
    assert all(((-1)**out.word(4, x).bit_count() - v) % 3 == 0 for x, v in table.items())
    assert isinstance(synthesise(4, table, copies_only=True), Obstruction)
    # Punctured pairs agree with opposite affine predictions at three
    # of four words. The missing point need not have a consistent sign.
    pairs = {x: (-1)**x.bit_count()*(1 if x < 4 else -1) for x in [1, 2, 3, 4, 8, 12]}
    out = synthesise(4, pairs)
    assert isinstance(out, Extension)
    assert all((-1)**out.word(4, x).bit_count() == t for x, t in pairs.items())
    # Conversely a zero prediction and a nonzero coordinate prediction
    # on the full cube can agree on exactly half the words.
    assert sum(affine(4, range(16), 1)) == 8


def fields(p):
    # For each reading consider the largest support on which it is legal.
    # Any binary affine interpolant also works on every subset.
    counts = Counter()
    for row in product(range(p), repeat=5):
        values = [(row[0]+sum(c for i, c in enumerate(row[1:]) if x >> i & 1)) % p
                  for x in range(16)]
        pts = [x for x in range(16) if values[x] < 2]
        if len(pts) < 11:
            continue
        slopes = sum(1 << i for i, c in enumerate(row[1:]) if c)
        errors = {values[x] ^ u for x, u in zip(pts, affine(4, pts, slopes))}
        if len(errors) == 2:
            assert len(pts) == 11
            assert tuple(values[x] for x in pts) not in {affine(4, pts, k) for k in range(32)}
            counts["exceptional"] += 1
        else:
            counts["interpolated"] += 1
    return counts


if __name__ == "__main__":
    threshold()
    for prime in (3, 5, 7):
        print(prime, dict(fields(prime)))
    print("All dense four-bit supports", dict(dense_four()))
