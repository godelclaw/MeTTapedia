#!/usr/bin/env python3
"""Can a closed six-port class have two copies of the rare rim words?

An exact finite test for a triangulated disk. The only input about trapped
classes is the frequency law Chamber.rigid. Edges between consecutive rim
sites are indexed by their *end*, including edge 0 from site 5 to site 0.
The disk argument and the scope of this computation are in the guide.
"""
from collections import Counter
from functools import reduce
from itertools import combinations, permutations, product
from operator import xor
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory, TemporaryFile


def name(w):
    names = {}
    return tuple(names.setdefault(x, len(names)) for x in w)


def fill(w):
    a = set(range(4)) - set(w[:4])
    b = set(range(4)) - set(w[3:] + w[:1])
    return any(x != y for x in a for y in b)


def words():
    # The two doubled patterns are entries 14 and 16 of Chamber.counts 0 1.
    raw = [w for w in product(range(4), repeat=6)
           if w == name(w) and all(w[i] != w[i-1] for i in range(6))
           and not fill(w)]
    assert len(raw) == 18
    edge = [name(w[i] ^ w[i-1] for i in range(6)) for w in raw]
    assert len(set(edge)) == 18
    return {w: 2 if i in (14, 16) else 1 for i, w in enumerate(edge)
            if i not in (0, 13)}


COUNTS = words()
WORDS = sorted(COUNTS)
assert [i for i, w in enumerate(WORDS) if COUNTS[w] > 1] == [2, 12]


def pairings(row):
    if not row:
        yield ()
    for i in range(1, len(row), 2):
        for a in pairings(row[1:i]):
            for b in pairings(row[i+1:]):
                yield ((row[0], row[i]),) + a + b


def stars(w, omit):
    """The allowed pairings for one binary coordinate of one field."""
    row = tuple(i for i, c in enumerate(w) if c != omit)
    for pairs in pairings(row):
        images = set()
        for flags in product((False, True), repeat=len(pairs)):
            v = list(w)
            for flag, ends in zip(flags, pairs):
                if flag:
                    for i in ends:
                        v[i] = 3 - omit - v[i]
            images.add(name(v))
        if images <= COUNTS.keys():
            assert len(images) * 2 == 2**len(pairs)
            yield tuple((i, j, w[i] != w[j]) for i, j in pairs)


# Number each star by its list of field types. Distinguish the two types
# of four-armed incidence and assign labels even to one-armed incidences.
INCIDENCE = (
    (4,), (7,), (6,), (3,), (2,), (2,), (1,), (0,), (8, 9), (0, 10),
    (1, 5), (2, 5), (11, 12), (2, 12), (3, 13), (14, 15), (6, 14),
    (11, 15), (12, 13), (8, 12), (9, 10), (13, 15), (12, 14),
    (10, 12), (9, 11), (7, 8), (4, 5), (0, 1, 2, 3), (2, 4, 6, 7),
    (5, 11))
# All rotations and reflections are distinguished by keeping the
# ports fixed. The duplicate slot 5 accommodates the second copy of 4.
STAR = {(w, j): list(stars(w, j)) for w in WORDS for j in range(3)}
FACES = {s: tuple(i for i, w in enumerate(WORDS)
                  if any(s in STAR[w, j] for j in range(3)))
         for ss in STAR.values() for s in ss}
assert len(FACES) == 29 and set(FACES.values()) == set(INCIDENCE)
INDEX = {t: s for s, t in FACES.items()}
OPTIONS = [[tuple(INCIDENCE.index(FACES[s]) for s in STAR[w, j])
            for j in range(3)] for w in WORDS]
KIND = [i for i in range(30) for _ in range(2)] + [13, 13]
ARCS = [INDEX[INCIDENCE[i]] for i in KIND]
UNCHANGED = [sum(1 << x for x, s in enumerate(ARCS)
                 if all(i != a and i != b for a, b, _ in s))
             for i in range(6)]


def diagrams():
    """Choose one spanning tree of the incidence graph to name the copies."""
    two = range(2)
    four = range(4)
    t = {(j, k): [2*u[0] + k for u in row] for j, row in enumerate(OPTIONS)
         for k in two if j not in (2, 12)}
    # Rows 2 and 12 are the only ones with four occurrences.
    for k in four:
        t[2, k] = [8+k, None, 54+k]
        t[12, k] = [44+k, None, None]
    for e, f, g in product(two, repeat=3):
        for k in two:
            for j, col, start, bit in ((10, 2, 9, e), (15, 1, 17, f), (14, 2, 15, g)):
                t[j, k][col] = 2*start + (k ^ bit)
        # Match rows 5 and 11 directly in c places. The unused copies of
        # 5 meet row 2. Those of 11 meet 12. Match the rest of 2 to 12.
        for c in range(3):
            for left in combinations(two, c):
                for right in permutations(two, c):
                    for u, v in zip(left, right):
                        t[5, u][1] = t[11, v][2] = 58+u
                    for a in permutations(four, 2-c):
                        for x, u in zip(a, sorted(set(two)-set(left))):
                            t[5, u][1] = t[2, x][1] = 22+u
                        for b in permutations(four, 2-c):
                            for y, v in zip(b, sorted(set(two)-set(right))):
                                t[11, v][2] = t[12, y][2] = 24+v
                            for d in permutations(sorted(set(four)-set(b))):
                                for x, y, k in zip(sorted(set(four)-set(a)), d, (26, 27, 60, 61)):
                                    t[2, x][1] = t[12, y][2] = k
                                for p in permutations(four):
                                    for i, k in enumerate(p):
                                        t[12, i][1] = 36+k
                                    yield tuple(map(tuple, t.values()))


def port_splits(rows):
    # The two other sides of the physical triangle at a port split
    # every two-element remainder of a row after the port side is removed.
    for u in UNCHANGED:
        side = {}
        for r in rows:
            x, y = [j for j in r if not (u >> j & 1)]
            if x not in side:
                side[x] = ({x}, set())
            if y not in side:
                side[y] = ({y}, set())
            a, b = side[x]
            c, d = side[y]
            if a is c:
                return False
            if b is c:
                continue
            same, other = a | d, b | c
            for z in same:
                side[z] = (same, other)
            for z in other:
                side[z] = (other, same)
    return True


def labels():
    # Integrate the six binary differences with value zero at site 0.
    z = [0]*len(KIND)
    for x in range(len(KIND)):
        v = 0
        for i in range(1, 6):
            v ^= 1 ^ (UNCHANGED[i] >> x & 1)
            z[x] |= v << i
        assert v == 1 ^ (UNCHANGED[0] >> x & 1)
    return z


LABELS = labels()


def bad_six(rows):
    # The obstruction of Binary.parity on a simple cycle of six projections.
    adj = [set() for _ in KIND]
    for x, y, z in rows:
        adj[x].update((y, z))
        adj[y].update((z, x))
        adj[z].update((x, y))
    for x, ns in enumerate(adj):
        for y in ns:
            if y < x:
                continue
            for z in adj[y]:
                if z <= x:
                    continue
                for a in adj[z]:
                    if a <= x or a == y:
                        continue
                    for b in adj[a]:
                        if b <= x or b == y or b == z:
                            continue
                        for c in adj[b] & ns:
                            if c <= y or c == z or c == a:
                                continue
                            p, q, r = (LABELS[i] ^ LABELS[j]
                                       for i, j in ((x, a), (y, b), (z, c)))
                            u, v = p ^ q, q ^ r
                            w = (u >> 1) | ((u & 1) << 5)
                            if ((u ^ w) & ((u & (v >> 1)) ^ (~u & v))).bit_count() & 1:
                                return True
    return False


def triples(rows):
    terms = [sum(1 << x for x in row) for row in rows]
    active = reduce(int.__or__, terms)
    links = {x: [] for x in range(len(KIND)) if active >> x & 1}
    types = [j for j in range(16) if j not in (2, 12) for _ in range(2)] + [2, 12]*4
    seen = {x: [] for x in links}
    for r, w, kind in zip(rows, terms, types):
        assert all(ARCS[x] in STAR[WORDS[kind], i] for i, x in enumerate(r))
        assert len(set(r)) == 3 and reduce(xor, (LABELS[x] for x in r)) == 0
        for x in r:
            links[x].append(w ^ (1 << x))
            seen[x].append(kind)
    assert all(tuple(sorted(row)) == FACES[ARCS[x]] for x, row in seen.items())
    assert all(len(s) == 1 << (len(ARCS[x])-1) for x, s in links.items())
    return active, links


def children(rows, links):
    """Grow proper three-colourings along a fixed order of the projections."""
    conn = {x: reduce(int.__or__, neighbours) for x, neighbours in links.items()}
    given = sum(1 << v for v in rows[0])
    todo = set(links).difference(rows[0])
    while todo:
        v = max(todo, key=lambda x: ((conn[x] & given).bit_count(), len(links[x])))
        mask = conn[v] & given
        assert mask
        todo.remove(v)
        given |= 1 << v
        yield v, mask


def triangles(rows, links):
    # The symmetry of the three sides fixes the initial row. Each new
    # projection must choose a side different from its previous neighbours.
    steps = list(children(rows, links))
    root = tuple(1 << v for v in rows[0])
    states = [root]
    for x, mask in steps:
        bit = 1 << x
        nxt = []
        for a, b, c in states:
            if not (mask & a):
                nxt.append((a | bit, b, c))
            if not (mask & b):
                nxt.append((a, b | bit, c))
            if not (mask & c):
                nxt.append((a, b, c | bit))
        states = nxt
    return states


def write_cases(out):
    examples = []
    counts = Counter()
    for rows in diagrams():
        counts["cases"] += 1
        if not port_splits(rows):
            continue
        counts["port"] += 1
        if bad_six(rows):
            continue
        counts["six"] += 1
        triples(rows)
        print(*UNCHANGED, file=out)
        print(*(x for r in rows for x in r), file=out)
        examples.append(rows)
    return examples, counts


def cases(data, examples):
    for r in examples:
        parts = list(map(int, next(data).split()))
        raw = list(map(int, next(data).split()))
        assert len(raw) % 3 == 0 and len(parts) == len(set(parts))
        active = reduce(int.__or__, parts)
        assert parts[:6] == [x & active for x in UNCHANGED]
        yield r, parts, list(zip(raw[::3], raw[1::3], raw[2::3]))
    assert next(data, None) is None


def reduce_row(pivots, x):
    while x:
        k = x.bit_length() - 1
        if k not in pivots:
            break
        x ^= pivots[k]
    return x


def insert(pivots, x):
    y = reduce_row(pivots, x)
    if y:
        pivots[y.bit_length() - 1] = y


def quotient(faces, count):
    # Assign formal vectors to the side types modulo triangle boundaries.
    pivots = {}
    for a, b, c in faces:
        insert(pivots, (1 << a) ^ (1 << b) ^ (1 << c))
    if reduce_row(pivots, 63):
        return None
    vectors = []
    width = 0
    for i in range(count):
        if i not in pivots:
            vectors.append(1 << width)
            width += 1
        else:
            t, v = pivots[i] ^ (1 << i), 0
            while t:
                bit = t & -t
                v ^= vectors[bit.bit_length()-1]
                t ^= bit
            vectors.append(v)
    return width, vectors


def area(faces, q):
    # Lift the mod-two boundary test to a tensor square, with one
    # incidence bit for each side type. A tensor is packed row by row.
    n, v = q

    def tensor(x, y):
        t = 0
        while x:
            b = x & -x
            t |= y << ((b.bit_length()-1)*n)
            x ^= b
        return t

    pivots = {}
    for a, b, c in faces:
        insert(pivots, tensor(v[a], v[b]) ^
               (((1 << a) ^ (1 << b) ^ (1 << c)) << (n*n)))
    for a in v:
        insert(pivots, tensor(a, a))
    s = 0
    rim = 63 << (n*n)
    for a in v[:6]:
        rim ^= tensor(s, a)
        s ^= a
    assert not s
    return not reduce_row(pivots, rim)


def hidden(parts, faces, links):
    # Any closed track would give two occurrences with the same signed
    # matching and identical bits on every physical side.
    for x, y in combinations(links, 2):
        if ARCS[x] != ARCS[y]:
            continue
        v = [not ((u >> x ^ u >> y) & 1) for u in parts]
        q = quotient((r for r in faces if all(v[i] for i in r)), len(parts))
        if q is not None:
            return True
    return False


def rim_readings(active):
    return [sum((1 << x) for x, v in enumerate(LABELS) if v >> i & 1) & active
            for i in range(6)]


def sector(links, rim):
    # At t read X(t) and the differences Y_j(t) + Y_0(t) of its mates.
    # This entire reading is constant on a monochromatic X-component.
    checks = []
    for x, row in links.items():
        others = reduce(int.__or__, row)
        mask = others | (1 << x)
        expected = {v & mask for v in rim}
        expected.update({v ^ others for v in expected})
        checks.append((mask, expected))
    return lambda v: all(v & m in s for m, s in checks)


def corners(parts, faces, links, active, rim):
    ok = sector(links, rim)
    supported = set()
    for r in faces:
        for i in r:
            if i < 6:
                for j in r:
                    if i != j and ok(rim[i] ^ active ^ parts[j]):
                        supported.add(i)
    return supported


def controls():
    # All actual colourings of the wheel using 1,2,3 on its rim and 0
    # at the hub. Each monochromatic sector of each bit reaches the rim.
    slots, rows = {}, set()
    for w in product((1, 2, 3), repeat=6):
        if len(set(w)) < 3 or any(w[i] == w[i-1] for i in range(6)):
            continue
        def slot(a):
            code = tuple((x ^ w[0]) not in (0, a) for x in w + (0,))
            return slots.setdefault(code, len(slots))
        rows.add(tuple(sorted(slot(a) for a in (1, 2, 3))))
    active = (1 << len(slots)) - 1
    links = {x: [] for x in slots.values()}
    for row in rows:
        mask = sum(1 << x for x in row)
        for x in row:
            links[x].append(mask ^ (1 << x))
    rim = [sum(1 << x for v, x in slots.items() if v[i]) for i in range(7)]
    parts = [active ^ rim[i] ^ rim[(i-1) % 6] for i in range(6)]
    parts += [active ^ rim[(i-1) % 6] ^ rim[6] for i in range(6)]
    assert len(set(parts)) == 12
    fan = [(i, 6+i, 6+(i+1) % 6) for i in range(6)]
    assert corners(parts, fan, links, active, rim[:6]) == set(range(6))
    assert area(fan, quotient(fan, 12))
    assert quotient(fan[:-1], 12) is None
    # Interchanging two consecutive rim edges preserves the mod-two sum
    # but changes the ordered area.
    swap = [(1-i if i < 2 else i, j, k) for i, j, k in fan]
    assert not area(swap, quotient(swap, 12))


def relative_readings(t, neighbours):
    # Alternate implementation for the last eight diagrams. Use one fixed
    # companion per row. Reversing the choice complements that observation
    # everywhere and does not change the test.
    for slot, pairs in neighbours.items():
        if len(pairs) == 4:
            mask = reduce(int.__or__, (p & (-p) for p in pairs))
            assert mask.bit_count() == 4
            side = next(i for i in t if not (i >> slot & 1))
            if not any((side ^ p) & mask in (0, mask)
                       for p in UNCHANGED if not (p >> slot & 1)):
                return False
    return True


def evaluate(exe):
    with TemporaryFile('w+') as stream:
        examples, counts = write_cases(stream)
        stream.seek(0)
        missing = Counter()
        with subprocess.Popen([exe], stdin=stream, stdout=subprocess.PIPE,
                              text=True) as proc:
            for r, parts, fs in cases(proc.stdout, examples):
                q = quotient(fs, len(parts))
                if q is None:
                    continue
                counts['sum'] += 1
                if not area(fs, q):
                    continue
                counts['area'] += 1
                active, links = triples(r)
                assert active == reduce(int.__or__, parts)
                reference = {tuple(sorted(t)) for t in triangles(r, links)
                             if relative_readings(t, links)}
                actual = {tuple(sorted(parts[i] for i in f)) for f in fs}
                assert actual == reference
                if hidden(parts, fs, links):
                    counts['hidden'] += 1
                viable = corners(parts, fs, links, active, rim_readings(active))
                if len(viable) == 6:
                    counts['visible'] += 1
                missing[tuple(sorted(set(range(6)) - viable))] += 1
            if proc.wait():
                raise RuntimeError('triangle generation failed')
    return counts, missing


def main():
    if not __debug__:
        raise RuntimeError('run Python with assertions enabled')
    controls()
    with TemporaryDirectory() as work:
        exe = Path(work) / 'faces'
        src = Path(__file__).with_name('make_p2_faces.cpp')
        subprocess.run(['c++', '-O3', '-std=c++17', src, '-o', exe], check=True)
        counts, missing = evaluate(exe)
    print(dict(counts))
    print('Missing rim triangles without closed tracks', sorted(missing.items()))
    assert counts == Counter(cases=138240, port=15064, six=7152, sum=630, area=8)
    assert missing == Counter({(0, 1): 2, (3, 4): 2, (2, 3, 4, 5): 2, (0, 1, 2, 5): 2})
    print('No two-sheet diagram survives.')


if __name__ == '__main__':
    main()
