"""Evaluate the physical code of a single edge on all 65,536 raw words at once."""

from itertools import product


N = 1 << 16
ALL = (1 << N) - 1


def plane(k):
    step = 1 << k
    return (ALL // ((1 << step) + 1)) << step


def signed(var, value):
    return var if value else -var


def pack(rows, h):
    # Positive sign first, followed by little-endian bits of the zero-based name.
    return bytes(b for row in rows for v in row
                 for b in [int(v > 0)]+[(abs(v)-1) >> j & 1 for j in range(h)])


def parse(blob, h):
    row = []
    for k in range(0, len(blob), h+1):
        name = 1 + sum(b << j for j, b in enumerate(blob[k+1:k+1+h]))
        row.append(signed(name, blob[k]))
        if len(row) == 3:
            yield tuple(row)
            row = []
    assert not row


def build():
    values = [None]
    rows = []
    aux = {}

    def new(mask):
        values.append(mask)
        return len(values)-1

    def force(value):
        u = new(ALL if value else 0)
        rows.append((signed(u, value),)*3)
        aux[u] = rows[-1:]
        return u

    top = force(True)
    raw = [[new(plane(8*i+k)) for k in range(8)] for i in range(2)]
    last = []
    byte = []
    for i in range(2):
        parity = []
        for j in raw[1-i]:
            u = force(False)
            for v in [j] + [top]*99:
                w = new(values[u] ^ values[v])
                for a, b in product((0, 1), repeat=2):
                    rows.append((signed(u, 1-a), signed(v, 1-b), signed(w, a ^ b)))
                aux[w] = rows[-4:]
                u = w
            parity.append(u)
        last.append(parity)
        old = [[-u, u] for u in raw[i]]
        for width in (2, 4, 8):
            blocks = []
            for j in range(0, len(old), 2):
                block = []
                on = ALL
                for hi, lo in product(old[j+1], old[j]):
                    k = len(block)
                    bit = j*(width//2)
                    mask = ALL
                    for a in range(width):
                        mask &= plane(8*i+bit+a) if k >> a & 1 else ALL ^ plane(8*i+bit+a)
                    w = new(mask)
                    block.append(w)
                    rows.extend([(-w, lo, lo), (-w, hi, hi), (w, -lo, -hi)])
                    aux[w] = rows[-3:]
                    on ^= mask
                assert not on
                blocks.append(block)
            old = blocks
        byte.append(old[0])
    return values, rows, aux, top, raw, last, byte


def truth(rows, values):
    out = ALL
    for row in rows:
        mask = 0
        for v in row:
            a = values[abs(v)]
            mask |= a if v > 0 else ALL ^ a
        out &= mask
    return out


def main():
    values, rows, aux, top, raw, last, byte = build()
    assert len(values)-1 == 1+2*1120
    assert len(aux) == len(values)-17
    assert truth(rows, values) == ALL
    for w, constraints in aux.items():
        values[w] ^= ALL
        assert truth(constraints, values) == 0
        values[w] ^= ALL
    h = (len(values)-2).bit_length()
    checks = 0
    for d in [(0, 0), (255, 0), (85, 170), (26, 236)]:
        base = rows.copy()
        for i, a in product(range(2), range(8)):
            u = signed(raw[i][a], d[i] >> a & 1)
            # Last prefix includes 99 true padding bits.
            v = signed(last[i][a], d[1-i] >> a & 1)
            base.append((u, v, u))
        ref = None
        for x in range(4):
            grid = base + [(signed(top, x >> i & 1), byte[i][d[i]], byte[i][d[i]]) for i in range(2)]
            assert len(grid) == 1+2*4129
            blob = pack(grid, h)
            assert len(blob) == (1+2*4129)*3*(h+1)
            if ref is None:
                ref = blob
            assert [i for i, (a, b) in enumerate(zip(ref, blob)) if a != b] == [
                3*(h+1)*(len(base)+j) for j in range(2) if x >> j & 1]
            out = truth(parse(blob, h), values)
            expected = sum(1 << ((d[0] ^ t) + 256*(d[1] ^ t)) for t in range(256 if x == 3 else 1))
            assert out == expected
            checks += N
    print(len(aux), "auxiliary changes,", checks, "assignment tests,", len(blob), "bits")


if __name__ == "__main__":
    main()
