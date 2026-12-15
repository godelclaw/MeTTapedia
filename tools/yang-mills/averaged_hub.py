"""Joint SU(2) energy tests at a common vertex of four marked plaquettes.

Run python3 averaged_hub.py --cover to check the geometric partition,
then run without --cover for the energy tests. Each shape can be checked
independently with --shape and each box with --case. The full calculation
is substantial. As in averaged_stress.py, every successful test includes
an integer replay after the numerical proposal.

A letter denotes an oriented coordinate ray out of a site. Lowercase
points in the positive direction. P denotes two faces sharing no ray,
T denotes a triangle, and a digit at the start specifies the common
axis of a star. In the last case translate the common link so that it
starts at zero, even if the common vertex was its other endpoint.
"""

import argparse
from itertools import combinations, pairwise, product

import numpy as np

from averaged_stress import (
    BITS,
    DEN,
    ORIGIN,
    A,
    Geometry,
    checked,
    inverse,
    mul,
    prices,
    split_words,
)

if not __debug__:
    raise RuntimeError("Enable assertions for the energy tests")

RAYS = "aAbBcCdD"


def ray(c):
    return "abcd".index(c.lower())


def vertex(pair):
    axes = tuple(sorted(ray(c) for c in pair))
    assert len(axes) == 2 and axes[0] < axes[1]
    return axes, sum(-2 * int(c.isupper()) * A[ray(c)] for c in pair)


def shapes():
    faces = [i + j for i in RAYS for j in RAYS if ray(i) < ray(j)]
    for p, q in combinations(faces, 2):
        if not set(p) & set(q):
            yield "P" + p + q
    for v in combinations(RAYS, 3):
        if len(set(map(ray, v))) == 3:
            yield "T" + "".join(v)
    for k in range(4):
        for size in (3, 4):
            for arms in combinations([c for c in RAYS if ray(c) != k], size):
                yield str(k) + "".join(arms)


def faces_at(name):
    if name[0] == "P":
        return [name[1:3], name[3:]]
    if name[0] == "T":
        return list(combinations(name[1:], 2))
    return [("abcd"[int(name[0])], c) for c in name[1:]]


def boundary(pair):
    (a, b), x = vertex(pair)
    # Positively oriented links, in the order of the four factors.
    return [
        (tuple(map(int, y)), k)
        for y, k in ((x, a), (x + 2 * A[a], b), (x + 2 * A[b], a), (x, b))
    ]


def incident(e):
    x, k = e
    return tuple(x) == ORIGIN or tuple(x + 2 * A[k]) == ORIGIN


def layout(name):
    faces = faces_at(name)
    links = list(dict.fromkeys(e for f in faces for e in boundary(f)))
    s, l, r, p = [], [], [], []
    signs = [1] * len(links)
    if name[0] == "P":
        assert len(links) == 8
        limits = [379] * 8
        signs[3] = signs[7] = -1
        for j, e in enumerate(links):
            (s if incident(e) else p).append(j)
        assert len(s) == 4
    elif name[0] == "T":
        assert len(links) == 9
        limits = [348] * 9
        for j, e in enumerate(links):
            if incident(e):
                s.append(j)
                limits[j] = 400
            else:
                p.append(j)
        for f in faces:
            signs[next(links.index(e) for e in boundary(f) if not incident(e))] = -1
        assert len(s) == 3
    else:
        k = int(name[0])
        assert len(links) == 1 + 3 * len(faces)
        limits = [361 if len(faces) == 3 else 370] * len(links)
        for j, (x, i) in enumerate(links):
            if (x, i) == (ORIGIN, k):
                s.append(j)
                limits[j] = 400
                signs[j] = -1
            elif i == k:
                p.append(j)
            elif x[k] == 0:
                l.append(j)
            else:
                r.append(j)
        assert len(s) == 1 and len(l) == len(r) == len(p) == len(faces)
    # The prescribed signs have the right product on each square.
    # Counting vertices also checks that there are no extra cycles.
    vertices = set()
    for x, k in links:
        vertices.update([x, tuple(x + 2 * A[k])])
    assert len(links) + 1 - len(vertices) == len(faces)
    for f in faces:
        assert sum(signs[links.index(e)] < 0 for e in boundary(f)) == 1
    # An outer link is disjoint from at least one of the tested faces.
    for j in p:
        x, k = links[j]
        assert any(
            {x, tuple(x + 2 * A[k])}.isdisjoint(
                z for y, i in boundary(f) for z in (y, tuple(y + 2 * A[i]))
            )
            for f in faces
        )
    for i, j in product(l, r):
        x, k = links[i]
        y, h = links[j]
        assert {x, tuple(x + 2 * A[k])}.isdisjoint({y, tuple(y + 2 * A[h])})
    return links, signs, limits, s, l, r, p


class Shift(Geometry):
    """Include auxiliary test words for one square in the common gauge."""

    def __init__(self, total, pair, mode, matching):
        self.total = total
        axes, self.offset = vertex(pair)
        super().__init__(axes)
        self.core()
        self.sides()
        if matching or mode == 2:
            self.joins()
        else:
            self.tight(mode)
        if matching and mode == 1:
            a, b = axes
            for c in set(range(4)) - set(axes):
                d = 6 - c - a - b
                for u, v, bit in product(range(2), repeat=3):
                    self.prism(u * A[a] + v * A[b] + bit * A[d], c + 1, True)
        elif matching and mode >= 2:
            self.layers(0, False)
            if mode >= 3:
                self.tangents(False)
        for f in self.faces:
            total.faces.add((*map(int, f[:4] + self.offset), *f[4:]))
        for w in self.groups:
            total.clique(w)

    def word(self, x, seq):
        return self.total.word(self.offset + x, seq)

    def tight(self, mode):
        a, b = self.plane
        roots = [A[a] * 0, 2 * A[a], 2 * A[a] + 2 * A[b], 2 * A[b]]
        for k in range(4):
            for n, x in enumerate(BITS):
                if x[k]:
                    continue
                t = n + 2 ** (3 - k)
                r = [w[n] for w in self.raw]
                s = [w[t] for w in self.raw]
                c = [self.word(q + x, (k + 1,)) for q in roots]
                l = [mul(r[i], c[(i + 1) % 4]) for i in range(4)]
                h = [mul(c[i], s[i]) for i in range(4)]
                for i, v in enumerate((a + 1, b + 1, -a - 1, -b - 1)):
                    self.clique(
                        [
                            (),
                            r[i],
                            s[i],
                            l[i],
                            h[i],
                            self.word(roots[i] + x, (v, k + 1, v)),
                            c[i],
                            c[(i + 1) % 4],
                        ]
                    )
                for i in range(4):
                    self.clique(
                        [
                            (),
                            l[i],
                            h[i],
                            mul(inverse(r[i - 1]), c[i - 1]),
                            mul(c[i], inverse(s[i - 1])),
                            c[i],
                        ]
                    )
                if mode:
                    for i in range(2):
                        w = [(), c[i], c[i + 2]]
                        for j in (1, -1):
                            ix = (i + (j < 0) * 3) % 4
                            iy = (i + (j < 0) * 2 + (j > 0)) % 4
                            t1, t2, u1, u2 = (r[ix], r[iy], s[ix], s[iy])
                            if j < 0:
                                t1, t2, u1, u2 = map(inverse, (t1, t2, u1, u2))
                            w.extend([t1, u1, mul(t1, t2), mul(u1, u2)])
                        self.clique(w)


def regions(name):
    """Lengths are in thousandths. Record bounds on the spokes or
    central link first, followed by any lateral links. Outer links
    always use [450,1000] by geometric separation."""
    if name[0] in "PT":
        n = 4 if name[0] == "P" else 3
        cutoff = 550 if n == 4 else 600
        for i, j in combinations(range(n), 2):
            yield (28,) * n, tuple(425 if k in (i, j) else 1000 for k in range(n)), 0
        for i in range(n):
            yield (
                tuple(28 if k == i else 425 for k in range(n)),
                tuple(425 if k == i else 1000 for k in range(n)),
                0,
            )
        for i in range(n):
            yield (425,) * n, tuple(cutoff if k == i else 1000 for k in range(n)), 0
        yield (cutoff,) * n, (1000,) * n, 0
        return
    n = len(name) - 1
    # Any short lateral link forces every opposite lateral link above .40.
    # Otherwise isolate one link in [.40,.60] or take all at least .60.
    high = (1000,) * (2 * n)
    for i in range(2 * n):
        yield (
            tuple(28 if j // n == i // n else 400 for j in range(2 * n)),
            tuple(400 if j == i else 1000 for j in range(2 * n)),
            1,
        )
        yield (400,) * (2 * n), tuple(600 if j == i else 1000 for j in range(2 * n)), 2
    yield (600,) * (2 * n), high, 3


def initial(name, zone):
    """Partition the range of the central length. The third entry
    controls the number of transverse sections of the central path."""
    if zone == 0:
        yield None, None, 0
        return
    if len(name) == 4:
        cuts = [[28, 1000], [28, 450, 1000], [28, 220, 420, 600, 1000]][zone - 1]
    else:
        cuts = [[28, 450, 1000], [28, 240, 450, 1000], [28, 125, 220, 420, 600, 1000]][
            zone - 1
        ]
    for a, b in pairwise(cuts):
        slices = 0
        if zone == 3 and b <= 420:
            slices = 1 if len(name) == 4 else 2
        if zone == 2 and len(name) == 5 and b <= 240:
            slices = 1
        yield a, b, slices


def cover(name):
    """Check all elementary intervals, including endpoints, and the
    center subdivision independently of the proposal algorithm."""
    cases = list(regions(name))
    for j in {z for _, _, z in cases}:
        if j == 0:
            continue
        ranges = list(initial(name, j))
        assert ranges[0][0] == 28 and ranges[-1][1] == 1000
        assert all(a < b for a, b, _ in ranges)
        assert all(b == c for (_, b, _), (c, _, _) in pairwise(ranges))
    n = len(cases[0][0])
    cuts = sorted({v for lo, hi, _ in cases for v in lo + hi})
    assert cuts[0] == 28 and cuts[-1] == 1000
    for cell in product(list(pairwise(cuts)), repeat=n):
        if name[0] not in "PT" and all(
            any(x < 400 for x, y in half) for half in (cell[: n // 2], cell[n // 2 :])
        ):
            continue
        assert any(
            len(lo) == len(hi) == n
            and all(a <= x and y <= b for a, b, (x, y) in zip(lo, hi, cell))
            for lo, hi, _ in cases
        ), (name, cell)


def verify_shapes(names):
    """Classify all triples and quadruples of high faces through a site."""
    rays = [a + b for a in RAYS for b in RAYS if ray(a) < ray(b)]
    assert len(rays) == 24 and len(set(names)) == len(names) == 156 + 32 + 80 + 60
    found = set()
    for size in (2, 3, 4):
        for row in combinations(rays, size):
            disjoint = [
                "P" + p + q for p, q in combinations(row, 2) if not set(p) & set(q)
            ]
            if disjoint:
                found.update(disjoint)
            elif size >= 3:
                common = set.intersection(*map(set, row))
                letters = set.union(*map(set, row))
                if common:
                    assert len(common) == 1
                    # Translation on the common axis preserves all other signs.
                    key = str(ray(next(iter(common))))
                    arms = letters - common
                else:
                    assert size == len(letters) == 3
                    key = "T"
                    arms = letters
                found.add(key + "".join(c for c in RAYS if c in arms))
    assert found == set(names)
    kinds = set()
    for name in names:
        layout(name)
        kind = (name[0] if name[0] in "PT" else "S", len(name))
        if kind not in kinds:
            cover(name)
            kinds.add(kind)


def bounds(name, case, a, b):
    links, signs, limits, s, l, r, p = layout(name)
    lower, upper, zone = list(regions(name))[case]
    lo = [28] * len(links)
    hi = [1000] * len(links)
    for j in p:
        lo[j] = 450
    if zone:
        assert len(s) == 1 and 28 <= a <= b <= 1000
        lo[s[0]], hi[s[0]] = a, b
    for j, x, y in zip(l + r if zone else s, lower, upper, strict=True):
        lo[j], hi[j] = x, y
    return links, signs, limits, lo, hi


def attempt(name, case, a, b, slices, strength):
    links, signs, limits, lo, hi = bounds(name, case, a, b)
    g = Geometry((0, 1))
    g.table = {}
    g.groups = {}
    g.raw = []
    seen = []
    for f in faces_at(name):
        Shift(g, f, strength, name[0] == "P")
        for x, k in boundary(f):
            if (x, k) not in seen:
                seen.append((x, k))
                g.raw.append(
                    [g.word(x + np.array(bit), (k + 1, k + 1)) for bit in BITS]
                )
    assert links == seen
    if slices:
        k = int(name[0])
        split_words(g, links.index((ORIGIN, k)), k, ORIGIN, slices)
    print(name, case, slices, strength, lo, hi, flush=True)
    return checked(g, links, signs, limits, lo, hi, prices(g.faces))


def certify(name, case, check=attempt):
    """Refine the central length only if an integer price is too low.
    In every subdivision all children must pass."""
    zone = list(regions(name))[case][2]
    target = 5160 if name[0] == "P" or len(name) == 5 else 4716

    def prove(a, b, slices, depth):
        def test(t, level):
            score = check(name, case, a, b, t, level)
            assert type(score) is int
            return score if 1000 * score >= DEN * target else 0

        score = test(slices, 0)
        if score:
            return score
        if not zone:
            for level in range(1, 4 if name[0] == "P" else 3):
                score = test(0, level)
                if score:
                    return score
        else:
            if b - a > 180 and depth < 3:
                mid = {(28, 1000): 450, (28, 450): 255, (28, 240): 120}.get(
                    (a, b), (a + b) // 2
                )
                assert a < mid < b
                return min(
                    prove(a, mid, int(mid < 450), depth + 1),
                    prove(mid, b, int(b < 450), depth + 1),
                )
            for t, level in [(2, 0), (2, 1), (2, 2)]:
                if t == slices and level == 0:
                    continue
                score = test(t, level)
                if score:
                    return score
        raise AssertionError((name, case, a, b, target))

    return min(prove(a, b, slices, 0) for a, b, slices in initial(name, zone))


def main():
    names = list(shapes())
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--cover", action="store_true", help="verify the shape and interval covers only"
    )
    parser.add_argument(
        "--shape", type=str, help="select one shape, e.g. Pabcd, Tabc or 2aAbd"
    )
    parser.add_argument(
        "--case", type=int, help="one box of the selected shape (zero based)"
    )
    args = parser.parse_args()
    verify_shapes(names)
    print(
        "Geometry verified:",
        len(names),
        "shapes,",
        sum(len(list(regions(n))) for n in names),
        "boxes",
    )
    if args.cover:
        return
    if args.case is not None and not args.shape:
        parser.error("--case requires --shape")
    if args.shape:
        if args.shape not in names:
            parser.error("unknown shape")
        names = [args.shape]
    for name in names:
        cases = range(len(list(regions(name))))
        if args.case is not None:
            if args.case not in cases:
                parser.error("case outside the cover")
            cases = [args.case]
        for j in cases:
            score = certify(name, j)
            print("certified", name, j, score * 10**6 // DEN, "millionths", flush=True)


if __name__ == "__main__":
    main()
