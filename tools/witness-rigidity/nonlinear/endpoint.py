"""Generate quadratic reconstruction certificates for the three-halves endpoint.

The catalogue contains homogeneous ternary quadratics on signs. A slot
may be fixed to +1, since simultaneous sign reversal preserves the form.
The extra slot in a decoder is the constant +1.
"""
import argparse
from itertools import combinations, product
from pathlib import Path
import re

MODULES = Path(__file__).resolve().parents[3] / "lean/mettapedia/Mettapedia/Combinatorics/WitnessRigidity"
CONFERENCE = 0xc8d098e0e89199e1a9dae2eae3abac

# A five-bit encoding found by searching for twelve balanced columns
# whose restrictions to the used words are quadratic, with every triple
# of columns uniform. The certificate below checks all six physical bits.
SIX = {1: 28, 2: 58, 4: 61, 5: 57, 6: 35, 7: 55, 8: 31, 9: 5, 10: 46, 11: 32,
       13: 17, 14: 6, 16: 48, 17: 8, 18: 54, 19: 26, 20: 37, 23: 19, 24: 43,
       27: 44, 28: 15, 29: 9, 30: 2, 31: 20}


def evaluate(t, x):
    r = 0
    while t:
        i, j = t & 7, t >> 3 & 7
        r += (-1)**(((x >> i) ^ (x >> j) ^ (t >> 6)) & 1)
        t >>= 8
    return r % 3


def orbits():
    for line in (MODULES / 'SpinCatalogue.lean').read_text().split('|')[1:]:
        n = int(line.split()[0])
        if n > 6:
            break
        for code in re.findall(r'0x[0-9a-f]+', line):
            t = int(code, 16)
            points = [x for x in range(1 << n) if evaluate(t, x)]
            if 8 * len(points) == 3 << n:
                yield n, t, points


def eliminate(rows, width):
    rank, piv = 0, []
    for j in range(width):
        i = next((i for i in range(rank, len(rows)) if rows[i][j]), None)
        if i is None:
            continue
        row = rows[i]
        rows[i] = rows[rank]
        row = [a * row[j] % 3 for a in row]
        rows[rank] = row
        for i, t in enumerate(rows):
            if i != rank and t[j]:
                rows[i] = [(x - t[j]*y) % 3 for x, y in zip(t, row)]
        rank += 1
        piv.append(j)
    return piv


def affine_chart(points):
    rows = [[1] + [(x >> j) & 1 for j in range(6)] for x in points]
    piv = eliminate(rows, 7)
    if len(piv) > 5:
        return None
    return {x: sum((x >> (j-1) & 1) << i for i, j in enumerate(piv[1:])) for x in points}


def charts(points):
    # A branch has at least twelve points. At affine dimension
    # at most four it lies on two independent affine hyperplanes.
    planes = set()
    for a in product(range(3), repeat=6):
        if next((c for c in a if c), 0) != 1:
            continue
        groups = [set(), set(), set()]
        for x in points:
            groups[sum(y for j, y in enumerate(a) if (x >> j) & 1) % 3].add(x)
        planes.update(frozenset(g) for g in groups if len(g) >= 12)
    candidates = {a & b for a, b in combinations(planes, 2) if len(a & b) >= 12}
    for group in sorted(map(sorted, candidates)):
        left = affine_chart(group)
        right = affine_chart(sorted(set(points) - set(group)))
        if left is not None and right is not None:
            return left | {x: 16 + y for x, y in right.items()}
    raise ValueError(points)


def parity_chart(points, n):
    # Eight words form a 3-cube. The sole quadratic dependency
    # there is parity. The four remaining words are affinely independent.
    groups = {}
    for g in combinations(points, 4):
        key = tuple(sum(x >> j & 1 for x in g) % 3 for j in range(n))
        for h in groups.setdefault(key, []):
            if set(g).isdisjoint(h):
                rest = sorted(set(points) - set(g) - set(h))
                return dict(zip(g + h + tuple(rest), (0, 3, 5, 6, 1, 2, 4, 7, 8, 9, 10, 12)))
        groups[key].append(g)
    raise ValueError(points)


# Code words for a conference section with one free bit. The last
# entry of each tuple is the extra bit carried by the code word.
# The eleven balanced sign columns on the twelve points come in pairs
# of identical rows here. Another quadratic splits each such pair.
PAIRS = {
    6: (0, 1), 7: (28, 1), 10: (0, 0), 11: (5, 1), 12: (28, 0), 13: (5, 0),
    14: (18, 0), 15: (18, 1), 16: (19, 1), 17: (31, 0), 18: (9, 1), 19: (20, 1),
    20: (7, 1), 21: (14, 0), 22: (10, 0), 23: (19, 0), 24: (25, 0), 25: (9, 0),
    26: (7, 0), 27: (14, 1), 28: (31, 1), 29: (10, 1), 30: (20, 0), 31: (25, 1),
}


def padded(j):
    # Relabel the same twelve points when a different sign is fixed.
    perm, offset = [((0, 1, 2, 3, 4), 8), ((0, 1, 3, 2, 4), 44),
                    ((0, 1, 4, 2, 3), 2), ((0, 1, 2, 3, 4), 20),
                    ((0, 1, 4, 3, 2), 15), ((0, 1, 3, 2, 4), 26)][j]
    cols = [i for i in range(6) if i != j]
    return {offset ^ (b << 6) ^ sum((x >> r & 1) << i for r, i in zip(perm, cols)): word
            for word, (x, b) in PAIRS.items()}


def certificate(n, t, points, j):
    live = [x for x in points if not (x >> j) & 1]
    d = n - 1 - int(j < n)
    if t == CONFERENCE and j < n:
        code = padded(j)
        live = live + [x + 64 for x in live]
        n += 1
        d += 1
    elif len(live) <= 6:
        code = {x: i for i, x in enumerate(live)}
    elif len(live) == 12:
        code = parity_chart(live, n)
    elif t == CONFERENCE:
        code = {v: k for k, v in SIX.items()}
    else:
        code = charts(live)
    assert sorted(code) == live and len(set(code.values())) == len(live)
    assert max(code.values()) < 1 << d
    neg = [sum(1 << u for u in range(128) if code.get(u % (1 << n), 0) >> i & 1)
           for i in range(d)]
    terms = [(d, d), *combinations(range(d+1), 2)]
    rows = [[(-1)**(((y >> a) ^ (y >> b)) & 1) % 3 for a, b in terms] +
            [(-1)**(x >> i & 1) % 3 for i in range(n)] for x, y in sorted(code.items())]
    piv = eliminate(rows, len(terms))
    polys = []
    for i in range(n):
        t = 0
        for p, row in zip(piv, rows):
            c = row[len(terms)+i]
            if c:
                a, b = terms[p]
                t = (t << 8) | 128 | ((c-1) << 6) | (b << 3) | a
        assert all(evaluate(t, y) == (-1)**(x >> i & 1) % 3 for x, y in code.items())
        polys.append(t)
    return neg, polys


def generate():
    lines = ['import Mettapedia.Combinatorics.WitnessRigidity.DecoderPacket', '',
             '/-!', '# Quadratic codes for the small signed forms', '',
             'Each row contains one column per code bit and one polynomial',
             'per sign. The last row of each group leaves every slot free.',
             'The verifier checks all the evaluations in parallel.', '-/', '',
             'namespace Mettapedia.Combinatorics.WitnessRigidity.Spin.Packed', '',
             'def packet : ℕ → ℕ → Packet']
    def vector(v):
        return '[' + ','.join(map(hex, v)) + ']'
    for n, t, points in orbits():
        for i in range(n+1):
            a, b = certificate(n, t, points, i)
            lines += [f'  | {hex(t)}, {i} =>', f'    ⟨{vector(a)},', f'     {vector(b)}⟩']
    lines += ['  | _, _ => ⟨[],[]⟩', '',
              'end Mettapedia.Combinatorics.WitnessRigidity.Spin.Packed', '']
    return '\n'.join(lines)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = generate()
    if args.output:
        with args.output.open('x') as out:
            out.write(result)
    else:
        assert result == (MODULES / 'DecoderBook.lean').read_text()
    print('Quadratic decoders checked:', result.count('    ⟨'))
