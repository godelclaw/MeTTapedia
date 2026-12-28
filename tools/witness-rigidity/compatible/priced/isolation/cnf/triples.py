"""Independently serialize, parse and exhaust small 3-CNF pattern tests."""
from itertools import product


def words(r):
    return product((0, 1), repeat=r)


def circuit(raw_count, slots):
    # Literal +/-j denotes variable j with a positive/negative sign.
    # Variable 1 is the forced truth value. Slot 0 addresses that constant.
    size = 1 + raw_count
    fixed = [(1, 1, 1)]
    features = []
    end = {}
    for vertex, local in enumerate(slots):
        for p in words(len(local)):
            size += 1
            fixed.append((size,) * 3)
            features.append((local, p, 0))
            for depth, (bit, j) in enumerate(zip(p, local), 1):
                prev = size
                a = (1 + j) * (1 if bit else -1)
                size += 1
                fixed.extend([(-size, prev, prev), (-size, a, a), (size, -prev, -a)])
                features.append((local, p, depth))
            end[vertex, p] = size

    def observe(y, local):
        return tuple(1 if j == 0 else y[j - 1] for j in local)

    def extend(y):
        return (1,) + y + tuple(int(observe(y, local)[:k] == p[:k])
                                for local, p, k in features)

    def instance(d, x):
        rows = list(fixed)
        for i, local in enumerate(slots):
            v = end[i, observe(d, local)]
            rows.append((1 if x[i] else -1, v, v))
        return rows
    return size, fixed, extend, instance


def pack(size, rows):
    r = (size - 1).bit_length()
    return tuple(bit for row in rows for v in row
                 for bit in (int(v > 0),) + tuple(((abs(v) - 1) >> j) & 1 for j in range(r)))


def parse(size, bits):
    h = (size - 1).bit_length() + 1
    assert len(bits) % (3 * h) == 0

    def literal(k):
        a = 1 + sum(bits[k + j] << (j - 1) for j in range(1, h))
        assert a <= size
        return a if bits[k] else -a

    return [tuple(literal(k + h*j) for j in range(3)) for k in range(0, len(bits), 3*h)]


def sat(rows, z):
    return all(any(z[abs(v)-1] == (v > 0) for v in row) for row in rows)


def test_gates():
    tried = 0
    for m in range(3):
        for local in product(range(3), repeat=m):
            w, fixed, extend, instance = circuit(2, (local,))
            assert w == 3 + 2**m * (m + 1)
            assert len(fixed) == 1 + 2**m * (1 + 3*m)
            codes = {extend(y) for y in words(2)}
            assert len(codes) == 4
            assert {z for z in words(w) if sat(fixed, z)} == codes
            tried += 2**w
            for d, x in product(words(2), words(1)):
                rows = parse(w, pack(w, instance(d, x)))
                required = {extend(y) for y in words(2)
                            if x[0] or all(y[j-1] == d[j-1] for j in local if j)}
                assert {z for z in codes if sat(rows, z)} == required
    return tried


def test_path():
    # Two oriented copies per edge. A single bit on each orientation.
    slots = ((1, 2, 0, 0), (1, 2, 3, 4), (3, 4, 0, 0))
    n = len(slots)
    w, fixed, extend, instance = circuit(4, slots)
    h = 1 + (w - 1).bit_length()
    assert w == 245 and len(fixed) + n == 628
    tried = mutations = 0
    for d in words(4):
        base = pack(w, instance(d, (0,) * n))
        for x in words(n):
            bits = pack(w, instance(d, x))
            changed = {i for i, pair in enumerate(zip(bits, base)) if pair[0] != pair[1]}
            assert changed == {3*h*(len(fixed) + i) for i in range(n) if x[i]}
            rows = parse(w, bits)
            assert rows == instance(d, x)
            assert sat(rows, extend(d))
            for y in words(4):
                first = (x[0] and x[1]) or y[:2] == d[:2]
                last = (x[1] and x[2]) or y[2:] == d[2:]
                assert sat(rows, extend(y)) == bool(first and last)
                tried += 1
        z = extend(d)
        for i in [0] + list(range(5, w)):
            assert not sat(fixed, z[:i] + (1-z[i],) + z[i+1:])
            mutations += 1
    return tried, mutations


if __name__ == "__main__":
    print("full assignments", test_gates())
    print("path checks and corrupted encodings", test_path())
