"""Finite controls for opposite rows with mixed terms over F3."""
from collections import Counter
from itertools import product

F = range(3)
plane = tuple(product(F, repeat=2))


def sub(a, b):
    return tuple((x-y) % 3 for x, y in zip(a, b, strict=True))


def neg(a):
    return tuple(-x % 3 for x in a)


def mid(y):
    # A two-site equality example on the three rows x = (1,t).
    a, b = y
    return (a+b) % 3, (a-b) % 3


def threshold():
    for t in F:
        words = {}
        for y in plane:
            a, b = mid(y)
            zs = [z for z in F if not ((1+t)*(a-z) % 3 or (1-t)*(b-z) % 3)]
            assert len(zs) == int(bool(t or not y[1]))
            if zs:
                words[y] = zs[0]
        if t:
            assert set(Counter(words.values()).values()) == {3}
        else:
            assert len(set(words.values())) == 3
    assert len(set(map(mid, plane))) == 9
    print("equality realized on three rows with 1 active site at the center")


def matrices():
    for a, b, c, d in product(F, repeat=4):
        yield tuple(((a*x+b*y) % 3, (c*x+d*y) % 3) for x, y in plane)


def fibers(m):
    return [frozenset(i for i, t in enumerate(m) if t == y) for y in sorted(set(m))]


def partition(rows):
    for a, b, c in product(*map(fibers, rows)):
        if len(a)+len(b)+len(c) == len(a | b | c) == 9:
            yield a, b, c


def exhaustive():
    # M(0) = identity by an output basis change. M(z)=I+zD.
    # B is the common xy term. Search arbitrary affine translations
    # of the three plus and three minus fibers that give partitions.
    mats = list(matrices())
    regular = interior = covers = 0
    for d in mats:
        ms = [plane, tuple(sub(x, neg(t)) for x, t in zip(plane, d)),
              tuple(sub(x, t) for x, t in zip(plane, d))]
        if any(len(set(m)) != 9 for m in ms):
            continue
        regular += 1
        for b in mats:
            pos = [tuple(sub(p, neg(q)) for p, q in zip(m, b)) for m in ms]
            minus = [tuple(sub(q, p) for p, q in zip(m, b)) for m in ms]
            if any(len(set(v)) != 3 for v in pos + minus):
                continue
            interior += 1
            assert len(set(b)) == 9
            for r, s in product(partition(pos), partition(minus)):
                assert all(len(u & v) == 1 for u in r for v in s)
                centers = [sub(pos[z][min(r[z])], neg(minus[z][min(s[z])]))
                           for z in F]
                # P_z(t) = P_z(0)+(M_z+B)t, likewise for S. Thus
                # C_z is M_z+B applied to its root, plus B-M_z
                # applied to the other root, up to a common constant.
                assert len(set(centers)) == 3
                for shift in plane:
                    hits = [ms[z].index(sub(shift, centers[z])) for z in F]
                    assert len(set(hits)) == 3
                covers += 1
    print("regular pencils", regular, "rank-one pairs", interior, "partitions", covers)
    assert covers


def singular():
    # A full one-site exact system. Both indices occur, and z=1 has
    # zero slope in y. A permitted probe needs no change of witness.
    def q(x, y, z):
        return ((1-z)*y+z-x*x) % 3, (z*z-z) % 3

    for x, y in product(F, repeat=2):
        ok = [z for z in F if not any(q(x, y, z))]
        assert bool(ok) == bool(x or not y)
        if ok:
            assert x*x % 3 in ok
    assert len({q(0, y, 1) for y in F}) == 1
    print("singular example is exact on all nine letters")


def partial_regularity():
    # Two full sign rows. Each center with unequal a,b has a regular
    # derivative for every witness. All other centers are singular.
    def q(t, y, z):
        a, b = y
        return (((1+t)*(a-z)+(1-t)*(b-z)) % 3,
                ((a-z)*(b-z)+1-t*t) % 3)

    tested = 0
    for b in plane:
        regular = all(len({sub(q(0, sub(b, neg(d)), z), q(0, sub(b, d), z))
                           for d in plane}) == 9 for z in F)
        assert regular == (b[0] != b[1])
        if not regular:
            continue
        table = {}
        for d in plane:
            for z, w in plane:
                if not any(q(1, sub(b, neg(d)), z) + q(-1, sub(b, d), w)):
                    assert (z, w) not in table
                    table[z, w] = d
        assert set(table.values()) == set(plane)
        for v in F:
            line = [sub(table[(v+e) % 3, (v-e) % 3], table[v, v]) for e in F]
            assert len(set(line)) == 3 and line[2] == neg(line[1])
            assert all(q(0, sub(b, neg(line[e])), (v+e) % 3) == q(0, b, v) for e in F)
            tested += 1
    print("mixed quadratic affine graphs", tested)


def barriers():
    # One representative per pair of opposite nonvertical directions.
    points = [(a, b, z) for a, b in plane if (a or b) == 1 for z in F]
    graphs = [sum(1 << i for i, (a, b, z) in enumerate(points)
                  if (x*a+y*b) % 3 == z) for x, y in plane]
    counts = Counter()
    for mask in range(1 << len(points)):
        if all(mask & g for g in graphs):
            counts[mask.bit_count()] += 1
            if mask.bit_count() == 3:
                assert len({p[:2] for i, p in enumerate(points) if mask & (1 << i)}) == 1
    assert min(counts) == 3 and counts[3] == 4
    print("barrier sizes up to sign", sorted(counts.items()))


if __name__ == "__main__":
    threshold()
    exhaustive()
    singular()
    partial_regularity()
    barriers()
