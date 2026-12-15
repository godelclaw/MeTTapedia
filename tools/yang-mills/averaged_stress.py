"""Tracial lower certificates for an SU(2) plaquette at the antipode.

The semidefinite solver proposes real linear combinations of ordered
quaternion words. Only the integer replay contributes to each bound.
Requires NumPy, SciPy and Clarabel (tested with 1.21.5, 1.8.0 and 0.11.1).
The solver can stop with a warning. Every multiplier and row is checked as
rounded integers with a residual cost. No solver tolerance enters the conclusion.

Run without options for all six planes or use --plane 23 to check one.
A single --case index selects one box of mean lengths in that plane.
The --cells option runs the shorter tests local to the four incident
cells instead. Those use no exterior cost and a different coefficient.
Use --cut for link and face tests restricted to opposite half-spaces.
The file averaged_stress_words.txt supplies auxiliary word lists for each
link direction. Two rows give square bases (four digits offset by four)
and their two axes. Then each line lists paths for one Gram matrix.
Lowercase letters step forward and uppercase letters step backward.
"""

import argparse
import math
from collections import Counter
from heapq import heapify, heappop, heappush
from itertools import combinations, pairwise, permutations, product
from pathlib import Path

import clarabel as cl
import numpy as np
import scipy.sparse as sp
from averaged_split import ORIGIN, inverse, loop

A = np.eye(4, dtype=int)
BITS = list(product(range(2), repeat=4))
SCALE = 10**9
DEN = 256 * SCALE**2


def step(p, i):
    return tuple(int(y) + (j == i) for j, y in enumerate(p))


def prices(faces, allowed=None):
    """Integer part of the extra price from cubes with only one charged face."""
    used = Counter()
    boundaries = []
    for f in faces:
        x = f[:4]
        i, j = f[4:]
        for k in set(range(4)) - {i, j}:
            for origin in (x, tuple(y - (t == k) for t, y in enumerate(x))):
                axes = {i, j, k}
                shell = {
                    (*base, *sorted(axes - {a}))
                    for a in axes
                    for base in (origin, step(origin, a))
                }
                assert len(shell) == 6 and f in shell
                shell.remove(f)
                if shell.isdisjoint(faces) and (
                    allowed is None or all(allowed(m) for m in shell)
                ):
                    used.update(shell)
                    boundaries.append((f, shell))
    result = Counter()
    for f, shell in boundaries:
        result[f] += DEN // sum(used[s] for s in shell)
    return result


def verify_words(links, signs, table, faces, p, q, rows, factor, splits=(), upper=()):
    """Expand the rounded certificate against the actual sixteen paths at each link."""
    assert len(signs) == len(links) and all(t in (1, -1) for t in signs)
    assert all(
        len(x) == 4
        and all(type(j) is int and j % 2 == 0 and abs(j) <= 8 for j in x)
        and 0 <= e < 4
        for x, e in links
    )
    assert len(p) == len(q) == len(links) and all(type(t) is int for t in p + q)
    assert len(set(table.values())) == len(table) and all(
        type(x) is int and x > 0 for x in table.values()
    )

    def letter(y, e):
        if y[e] % 2 == 0 and not any(k % 2 for k in y[e + 1 :]):
            return ()
        return (table[(*y, e)],)

    cnt = Counter()
    for a in set(faces):
        assert len(a) == 6 and all(type(x) is int for x in a)
        y, u, v = a[:4], a[4], a[5]
        assert 0 <= u < v < 4 and all(-8 <= j <= 8 for j in y)
        w1 = letter(y, u) + letter(step(y, u), v)
        w2 = letter(y, v) + letter(step(y, v), u)
        cnt[()] += DEN + factor[a]
        cnt[loop(w1, w2)] -= DEN + factor[a]
    words = []
    for b, (y, e) in enumerate(links):
        W = []
        for bits in product(range(2), repeat=4):
            t = tuple(u + v for u, v in zip(y, bits))
            W.append(letter(t, e) + letter(step(t, e), e))
        words.append(Counter(W))
        for w in W:
            cnt[loop(w, ())] -= p[b] * SCALE * 16 * signs[b]
            for z in W:
                cnt[loop(w, z)] += q[b] * SCALE
    n = 0
    for pair in rows:
        n += 1
        for k, (w, t) in enumerate(pair):
            assert type(t) is int and all(type(i) is int and i != 0 for i in w)
            cnt[()] -= 256 * t * t
            for z, u in pair[:k]:
                cnt[loop(w, z)] -= 512 * t * u
    # A split term carries the full word and an arbitrary first half.
    # Reconstruct the second half and all probabilities from the ordered paths.
    for index, data in splits:
        assert len(upper) == len(links) and all(
            type(t) is int and 0 <= t <= 1000 for t in upper
        )
        assert 0 <= index < len(links)
        m = words[index]
        cap = upper[index]
        for pair in data:
            assert all(
                type(w) is tuple and type(a) is tuple and type(s) is int
                for (w, a), s in pair
            )
            for (w, a), s in pair:
                assert w in m and 16 % m[w] == 0 and type(s) is int
                assert all(type(i) is int and i != 0 for i in a)
                z = mul(inverse(w), a)
                for (u, b), t in pair:
                    y = mul(inverse(u), b)
                    cost = 256 * 10**6 * s * t
                    cnt[loop(a, b)] += cost
                    cnt[loop(z, y)] += cost
                    if w == u:
                        cnt[loop(a, b)] -= (cost // 1000) * (1000 + cap) * (16 // m[w])
    v = cnt.pop(()) - sum(map(abs, cnt.values()))
    assert type(v) is int
    print(n, "integer squares", flush=True)
    return v


def squares(groups, dual, scale=SCALE):
    g = 0
    for words in groups:
        n = len(words)
        sl = n * (n + 1) // 2
        C = np.zeros((n, n))
        C[np.tril_indices(n)] = dual[g : g + sl]
        C = (C + C.T) / np.sqrt(2.0)
        np.fill_diagonal(C, C.diagonal() / np.sqrt(2.0))
        g += sl
        eigen, B = np.linalg.eigh(C)
        for coeffs in np.rint(scale * (np.sqrt(eigen.clip(0))[:, None] * B.T)):
            v = [(w, int(t)) for w, t in zip(words, coeffs) if t]
            if v:
                yield v
    assert g == len(dual)


def mul(*parts):
    w = []
    for a in parts:
        for i in a:
            if w and i == -w[-1]:
                w.pop()
            else:
                w.append(i)
    return tuple(w)


class Geometry:
    """Generate Gram matrices, which are free to contain arbitrary words.
    Only the face list, the letter table and the integer sums of squares
    cross the boundary into verify_words(). It reconstructs the physical means.
    """

    def __init__(self, plane):
        self.plane = plane
        a, b = plane
        self.roots = [ORIGIN, 2 * A[a], 2 * A[b], ORIGIN]
        self.faces = set()
        self.table = {}
        self.groups = {}
        self.halves = []
        self.raw = []
        for t, (x, k) in enumerate(zip(self.roots, plane * 2)):
            row = [self.word(x + np.array(bit), (k + 1, k + 1)) for bit in BITS]
            self.clique([(), *row])
            self.raw.append(row if t < 2 else list(map(inverse, row)))

    def word(self, point, seq):
        y = list(map(int, point))
        w = []
        for v in seq:
            i = abs(int(v)) - 1
            if v < 0:
                y[i] -= 1
            if y[i] % 2 or any(u % 2 for u in y[i + 1 :]):
                w.append(
                    (1 if v > 0 else -1)
                    * self.table.setdefault((*y, i), len(self.table) + 1)
                )
            if v > 0:
                y[i] += 1
        return mul(w)

    def paths(self, x, steps):
        return [self.word(x, s) for s in steps]

    def clique(self, w):
        w = tuple(sorted(set(w)))
        if len(w) > 1:
            self.groups[w] = None

    def box(self, x, dims):
        for i, j in combinations([k for k in range(4) if dims[k]], 2):
            for d in product(
                *(range(1 + n - (s in (i, j))) for s, n in enumerate(dims))
            ):
                self.faces.add((*map(int, x + np.array(d)), i, j))

    def core(self):
        # The four fine cells incident to the marked middle face.
        a, b = self.plane
        self.box(ORIGIN, np.ones(4, dtype=int) + 2 * A[a] + 2 * A[b])
        for f in sorted(self.faces):
            p = np.array(f[:4])
            i, j = f[4:]
            w = self.paths(p, [(i + 1, j + 1), (j + 1, i + 1), (i + 1,), (j + 1,)])
            t = w[2:] + [self.word(p + A[i], (j + 1,)), self.word(p + A[j], (i + 1,))]
            self.clique([(), *w, *t, *map(inverse, t)])
        for s in (0, 1):
            u, v = (a + 1) * (-1 if s else 1), b + 1
            for n, x in enumerate(BITS):
                w = self.paths(
                    2 * s * A[a] + x, sorted(set(permutations((u, u, v, v))))
                )
                r = [self.raw[(i + s) % 4][n] for i in range(4)]
                self.clique([(), *w, r[0], inverse(r[1]), inverse(r[3]), r[2]])

    def sides(self):
        data = (
            Path(__file__)
            .with_name("averaged_stress_words.txt")
            .read_text()
            .splitlines()
        )
        for x, i in zip(self.roots, self.plane * 2):
            x = np.array(x)
            start = data.index("direction " + str(i)) + 1
            for row in data[start + 1 : start + 3]:
                for f in row.split():
                    self.faces.add(
                        (
                            *map(int, x + [int(v) - 4 for v in f[:4]]),
                            int(f[4]),
                            int(f[5]),
                        )
                    )
            for row in data[start + 3 :]:
                if row.startswith("direction"):
                    break
                self.clique(
                    self.paths(
                        x,
                        [
                            tuple(
                                "abcdDCBA".index(c) + 1
                                if c.islower()
                                else "abcdDCBA".index(c) - 8
                                for c in w
                            )
                            for w in row.split()
                        ],
                    )
                )

    def joins(self):
        # Couple the two path families differing in one translation bit.
        # Include the diagonal words passing through the common corners.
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
                p = [mul(inverse(r[i - 1]), c[i - 1]) for i in range(4)]
                q = [mul(c[i], inverse(s[i - 1])) for i in range(4)]
                for i, v in enumerate((a + 1, b + 1, -a - 1, -b - 1)):
                    self.clique([l[i], h[i], self.word(roots[i] + x, (v, k + 1, v))])
                    self.clique(
                        [
                            (),
                            r[i],
                            inverse(r[i - 1]),
                            s[i],
                            inverse(s[i - 1]),
                            l[i],
                            h[i],
                            p[i],
                            q[i],
                            *map(inverse, c),
                            *c,
                        ]
                    )
                self.clique([(), *l, *h, *p, *q])
                for i in range(2):
                    if k in self.plane:
                        self.clique(
                            [
                                (),
                                *c,
                                *[
                                    u[j] if j % 2 == i else inverse(u[j])
                                    for j in range(4)
                                    for u in (r, s, l, h)
                                ],
                            ]
                        )
                    w = [(), c[i], c[i + 2]]
                    for j in (1, -1):
                        ix = (i + (j < 0) * 3) % 4
                        iy = (i + (j < 0) * 2 + (j > 0)) % 4
                        t1, t2, u1, u2 = (r[ix], r[iy], s[ix], s[iy])
                        if j < 0:
                            t1, t2, u1, u2 = map(inverse, (t1, t2, u1, u2))
                        w.extend(
                            [
                                t1,
                                u1,
                                mul(t1, t2),
                                mul(u1, u2),
                                mul(t1, t2, c[i + 2]),
                                mul(c[i], u1, u2),
                                mul(t1, c[(i + j) % 4], u2),
                            ]
                        )
                    self.clique(w)

    def prism(self, corner, signed_axis, inside, wide=True):
        # Opposite corners of a 2 by 2 square in adjacent parallel sheets.
        a, b = self.plane
        e = abs(signed_axis) - 1
        z = signed_axis

        def at(x):
            return corner + x[0] * A[a] + x[1] * A[b]

        def routes(x, y):
            steps = tuple(
                t
                for i, j, k in zip(x, y, self.plane)
                for t in [int(np.sign(j - i)) * (k + 1)] * abs(i - j)
            )
            return sorted(set(permutations(steps)))

        roots = [(0, 0), (2, 0), (2, 2), (0, 2)]
        if inside:
            m = (1, 1)
            w = [(z,)]
            for r in roots:
                w.extend((*p, z, *inverse(p)) for p in routes(m, r))
            self.clique(self.paths(at(m), w))
            for i, r in enumerate(roots):
                w = [(), (z,)]
                for dest in (roots[i - 1], roots[(i + 1) % 4]):
                    for p in routes(r, dest):
                        w.extend(
                            [p, (z, *p), (*p, z), (*p, z, *inverse(p)), (p[0], z, p[1])]
                        )
                w.extend((*p, z, *inverse(p)) for p in routes(r, m))
                self.clique(self.paths(at(r), w))
        else:
            self.box(corner - (z < 0) * A[e], 2 * A[a] + 2 * A[b] + A[e])
        for i in (0, 3) if inside else (0, 1) if wide else (0,):
            r = roots[i]
            w = [(), self.word(at(r), (z,))] if inside else []
            paths = [
                self.word(at(r), (*p[:j], z, *p[j:]))
                for p in routes(r, roots[i - 2])
                for j in range(5)
            ]
            for j in range(4):
                self.clique(w + paths[j::5] + paths[j + 1 :: 5])
            if not inside:
                self.clique(paths[::5] + paths[4::5])

    def layers(self, extra, wide):
        # The central sheets and up to four outward steps or detours.
        a, b = self.plane
        for c in set(range(4)) - set(self.plane):
            d = 6 - c - a - b
            for u, v, bit in product(range(2), repeat=3):
                x = u * A[a] + v * A[b] + bit * A[d]
                self.prism(x, c + 1, True)
                for sg in (-1, 1):
                    for j, (s, t) in enumerate(
                        [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1)][: extra + 1]
                    ):
                        y = x + ((sg > 0) + sg * s) * A[c] + (2 * bit - 1) * t * A[d]
                        self.prism(y, sg * (c + 1), False, wide or not j)

    def twin(self, p, k, i, j, inside):
        for s, t in product((-1, 1), repeat=2):
            x = p + (s < 0) * A[i] + (t < 0) * A[j]
            a, b, c = k + 1, s * (i + 1), t * (j + 1)
            w = sorted(set(permutations((a, a, b, c))))
            if inside:
                w.extend([(), (a, a), (b, c), (c, b)])
            self.clique(self.paths(x, w))

    def tangents(self, external):
        a, b = self.plane
        dims = [4 if k in self.plane else 2 for k in range(4)]
        for x in product(*(range(d) for d in dims)):
            for k in self.plane:
                if x[k] > 1:
                    continue
                for i, j in combinations(
                    [n for n in range(4) if n != k and x[n] + 1 < dims[n]], 2
                ):
                    self.twin(np.array(x), k, i, j, True)
        for k in self.plane:
            l = a + b - k
            c, d = sorted(set(range(4)) - set(self.plane))
            for bit, sg in product(range(2), (-1, 1)):
                x = bit * A[c] + ((sg < 0) * 3) * A[k]
                for h in range(2):
                    p = x + h * A[d]
                    u, v = sg * (k + 1), l + 1
                    for t in (0, 1):
                        w = sorted(set(permutations((u, u, u, v, v))))
                        w.extend(
                            [(), (u,), (u, u), (v, v), (u, u, u), (u, v, v), (v, v, u)]
                        )
                        self.clique(self.paths(p + t * A[l], w))
                    for pos in (0, -1):
                        for z in (u, v):
                            w = [
                                t
                                for t in sorted(set(permutations((u, u, u, v, v, v))))
                                if t[pos] == z
                            ]
                            self.clique(self.paths(p, [(), *w]))
            if external:
                for i, j in ((c, d), (d, c)):
                    for t in (-1, 1):
                        p = t * A[i]
                        self.box(p, 3 * A[k] + A[i] + A[j] + 3 * A[l])
                        for r in range(4):
                            for u in range(2):
                                self.twin(p + r * A[l] + u * A[k], k, i, j, False)


class PathGraph:
    """Two rounds of swaps and square detours, pruned away from the specified paths."""

    def __init__(self):
        self.index = {}
        self.plaq = {}
        self.f = set()
        self.axes = A

    def key(self, a):
        a = tuple(a)
        return self.index.setdefault(a, len(self.index))

    def eadd(self, i, j, c):
        if i != j:
            self.f.add(
                (min(i, j), max(i, j), self.plaq.setdefault(tuple(c), len(self.plaq)))
            )

    def path(self, p):
        return self.key(mul(p))

    def extend(self, path, limit):
        """Exchange adjacent steps or replace one step by three sides of a square."""
        i = self.key(path)
        x = np.zeros(4, dtype=int)
        for t, a in enumerate(path):

            def add(b, word, a=a, x=x):
                u, v = sorted((abs(a) - 1, abs(b) - 1))
                y = (
                    x
                    - (self.axes[abs(a) - 1] if a < 0 else 0)
                    - (self.axes[abs(b) - 1] if b < 0 else 0)
                )
                self.eadd(i, self.path(word), (*y, u, v))

            if t + 1 < len(path):
                b = path[t + 1]
                if abs(a) != abs(b):
                    add(b, (*path[:t], b, a, *path[t + 2 :]))
            if len(path) + 2 <= limit:
                for b in (-4, -3, -2, -1, 1, 2, 3, 4):
                    if abs(a) != abs(b):
                        add(b, (*path[:t], b, a, -b, *path[t + 1 :]))
            x += np.sign(a) * self.axes[abs(a) - 1]

    def trim(self):
        d = set(self.index.values())
        keep = set(self.H)
        f = self.f
        while True:
            deg = Counter(v for i, j, c in f for v in [i, j])
            u = keep | {v for v in d if deg[v] > 1}
            if len(u) == len(d):
                break
            f = {(i, j, c) for i, j, c in f if i in u and j in u}
            d = u
        a = {k: j for j, k in enumerate(sorted(d))}
        b = {k: j for j, k in enumerate(sorted({c for i, j, c in f}))}
        self.index = {q: a[i] for q, i in self.index.items() if i in a}
        self.H = [a[i] for i in self.H]
        self.f = {(a[i], a[j], b[c]) for i, j, c in f}
        self.plaq = {q: b[i] for q, i in self.plaq.items() if i in b}


def cliques(n, edges):
    """Min-degree elimination. Any family of word lists can be used."""
    neigh = [set() for _ in range(n)]
    for i, j in edges:
        if i != j:
            neigh[i].add(j)
            neigh[j].add(i)
    h = [(len(v), i) for i, v in enumerate(neigh)]
    heapify(h)
    keep = [set() for _ in range(n)]
    out = []
    while h:
        d, i = heappop(h)
        if neigh[i] is None or d != len(neigh[i]):
            continue
        X = neigh[i]
        neigh[i] = None
        if not any(X.issubset(out[k]) for k in keep[i]):
            c = X | {i}
            for j in c:
                keep[j].add(len(out))
            out.append(c)
        for j in X:
            neigh[j].remove(i)
            neigh[j].update(X - {j})
            heappush(h, (len(neigh[j]), j))
    return out


def split_words(g, index, axis, origin, slices):
    """Use one or both transverse sections of the two-link paths.
    Each half-word is transported to the same point before comparison."""
    assert slices in (1, 2)
    i = axis
    O = np.array(origin)
    term = Counter()
    for bits in BITS:
        seq = tuple(j + 1 for j, t in enumerate(bits) if t)
        v = i + 1
        full = mul(seq, (v, v), inverse(seq))
        W = g.word(O, full)
        assert W == g.word(O + bits, (v, v))
        term[full] += 1
    for goal in range(1, 1 + slices):
        acc = []
        tails = [[], []]
        for j, (full, nr) in enumerate(term.items()):
            # first or second unit crossing of this axis
            k = full.index(i + 1) + 1
            if goal == 2:
                k = full.index(i + 1, k) + 1
            dirs = tuple(-e for e in full[:k] if abs(e) != i + 1)
            for d in sorted(set(permutations(dirs))):
                tails[0].append(mul(full[:k], d))
                tails[1].append(mul(inverse(full[k:]), d))
                P = g.word(O, (*full[:k], *d))
                W = g.word(O, full)
                Q = mul(inverse(W), P)
                acc.append((j, nr, W, P, Q))
        g.halves.append((index, [(w, a) for j, n, w, a, b in acc]))
        assert all(g.raw[index].count(w) == n for j, n, w, a, b in acc)
        g.clique([t[3] for t in acc])
        g.clique([t[4] for t in acc])
        for (u, n), (v, m) in combinations(term.items(), 2):
            ps = [t[3] for t in acc if t[2] == g.word(O, u)]
            qs = [t[3] for t in acc if t[2] == g.word(O, v)]
            h = [(), mul(g.word(O, u), inverse(g.word(O, v)))]
            if len(ps) * len(qs) <= 4:
                g.clique(h + [mul(x, inverse(y)) for x, y in product(ps, qs)])
            else:
                for t in ps:
                    g.clique(h + [mul(t, inverse(y)) for y in qs])
                for s in qs:
                    g.clique(h + [mul(x, inverse(s)) for x in ps])
        for j, paths in enumerate(tails):
            G = PathGraph()
            G.H = [G.path(z) for z in paths]
            start = 0
            for _ in range(2):
                pts = list(G.index)[start:]
                start += len(pts)
                for z in pts:
                    G.extend(z, 6)
            G.trim()
            r = O + j * 2 * A[i]
            X = [g.word(r, w) for w in G.index]
            for f in G.plaq:
                g.faces.add((*map(int, r + np.array(f[:4])), *f[4:]))
            groups = cliques(len(X), [*[p[:2] for p in G.f], *combinations(G.H, 2)])
            for group in groups:
                g.clique([X[t] for t in group])


def optimize(g, lo, hi, weight, *, signs, factor):
    """Propose multipliers using semidefinite relaxation. The values of
    the primal and dual objectives have no role in the certificate."""
    labels = {}

    def energy(w, z=()):
        key = loop(w, z)
        if not key:
            return {}
        return {labels.setdefault(key, len(labels)): 1.0}

    def add(*parts):
        t = Counter()
        for v in parts:
            t.update(v)
        return t

    def aff(v, a, b=0.0):
        return {k: x * a for k, x in v.items()} | {None: b}

    def cos(w, z=()):
        return aff(energy(w, z), -1.0, 1.0)

    def face(f):
        x = f[:4]
        a, b = f[4] + 1, f[5] + 1
        return energy(g.word(x, (a, b, -a, -b)))

    objective = Counter()
    cuts = []
    for i, (w, l, u, c) in enumerate(zip(g.raw, lo, hi, weight)):
        m = {labels.setdefault(("m", i), len(labels)): 1.0}
        objective.update(aff(m, c))
        rr = add(*(cos(x, y) for x in w for y in w))
        v = add(*(cos(x) for x in w))

        # A secant of sqrt on [l^2,t^2] and an auxiliary penalty variable.
        # Only the resulting p and q are used in the replay.
        def sec(t, l=l, m=m, v=v, i=i, rr=rr):
            t0 = -1 / (t + l)
            return add(
                m,
                aff(v, signs[i] / 16.0, signs[i]),
                aff(rr, t0 / 256, t0 * (1 + t * l)),
            )

        cuts.extend(
            (
                aff(rr, 1 / 256, 1 - l * l),
                sec(1),
                m,
                aff(rr, -1 / 256, u * u - 1),
                sec(u),
            )
        )
    for f in sorted(g.faces):
        e = face(f)
        cuts.append(e)
        objective.update(aff(e, 1 + factor[f] / DEN))
    rows = []
    cols = []
    data = []
    rhs = []

    def include(row, scale):
        for k, r in row.items():
            if k is None:
                continue
            rows.append(len(rhs))
            cols.append(k)
            data.append(-scale * r)
        rhs.append(scale * row.get(None, 0.0))

    for row in cuts:
        include(row, 1.0)
    cones = [cl.NonnegativeConeT(len(cuts))]
    for words in g.groups:
        cones.append(cl.PSDTriangleConeT(len(words)))
        for j, w in enumerate(words):
            for z in words[:j]:
                include(cos(w, z), math.sqrt(2))
            include({None: 1.0}, 1.0)
    offset = 0
    for index, suffix in g.halves:
        cap = hi[index]
        cones.append(cl.PSDTriangleConeT(len(suffix)))
        multiplicity = Counter(g.raw[index])
        for j, (w, a) in enumerate(suffix):
            for i, (u, b) in enumerate(suffix[: j + 1]):
                r = mul(inverse(w), a)
                s = mul(inverse(u), b)
                d = (1 + cap) * 16 / multiplicity[w] - 1 if w == u else -1
                include(
                    add(aff(cos(a, b), d, d), aff(cos(r, s), -1, -1)),
                    math.sqrt(2) if i < j else 1.0,
                )
                offset += 1
    n = len(labels)
    con = sp.csc_matrix((data, (rows, cols)), shape=(len(rhs), n))
    opt = cl.DefaultSettings()
    opt.max_threads = 1
    opt.verbose = False
    target = np.array([objective[i] for i in range(n)])

    sol = cl.DefaultSolver(
        sp.csc_matrix((n, n)), target, con, np.array(rhs), cones, opt
    ).solve()
    print("solver status", sol.status, flush=True)
    p = []
    q = []
    for i, (l, u) in enumerate(zip(lo, hi)):
        a, b, _, d, e = sol.z[5 * i : 5 * i + 5]
        p.append(max(0, min(round(SCALE * (b + e)), round(SCALE * weight[i]))))
        q.append(round(SCALE * (b / (1 + l) + e / (l + u) + d - a)))
    dual = sol.z
    first = len(dual) - offset
    start = first
    data = []
    for index, suffix in g.halves:
        end = start + len(suffix) * (len(suffix) + 1) // 2
        data.append((index, squares([suffix], dual[start:end], SCALE // 1000)))
        start = end
    return p, q, squares(g.groups, dual[len(cuts) : first]), data


def attempt(ij, lower, upper, level, four_cells=False, cut=False):
    g = Geometry(ij)
    g.core()
    core = g.faces.copy()
    g.sides()
    g.joins()
    if four_cells:
        # Auxiliary words outside the cells remain admissible in Gram
        # matrices. Only squares with all four vertices inside are charged.
        g.faces = core
        a, b = ij
        for c in set(range(4)) - set(ij):
            d = 6 - c - a - b
            for u, v, bit in product(range(2), repeat=3):
                g.prism(u * A[a] + v * A[b] + bit * A[d], c + 1, True)
        assert len(core) == 148
        for f in g.faces:
            assert all(0 <= f[k] <= 1 + 2 * (k in ij) - (k in f[4:]) for k in range(4))
    else:
        g.layers([0, 0, 2, 2, 4][level], level >= 4)
        if level:
            g.tangents(level >= 3)
    i, j = ij
    links = [
        (ORIGIN, i),
        (step(step(ORIGIN, i), i), j),
        (step(step(ORIGIN, j), j), i),
        (ORIGIN, j),
    ]
    signs = (1, 1, 1, -1)
    if cut:
        assert four_cells
        options = []
        for c, s in product(range(4), (-1, 1)):

            def inside(f, c=c, s=s):
                return f[c] >= 0 if s < 0 else f[c] + (c in f[4:]) <= 1 + 2 * (c in ij)

            assert all(inside(f) for f in g.faces)
            options.append(prices(g.faces, inside))
        factor = {f: min(o[f] for o in options) for f in g.faces}
    else:
        factor = Counter() if four_cells else prices(g.faces)
    bound = checked(
        g, links, signs, (379 if four_cells else 400,) * 4, lower, upper, factor
    )
    target = 282 if cut else 265 if four_cells else 377
    assert bound * 100 >= target * DEN, (ij, lower, upper, bound)
    return bound


def checked(g, links, signs, limits, lo, hi, factor):
    p, q, rows, splits = optimize(
        g,
        [x / 1000 for x in lo],
        [x / 1000 for x in hi],
        [x / 100 for x in limits],
        signs=signs,
        factor=factor,
    )
    value = verify_words(links, signs, g.table, g.faces, p, q, rows, factor, splits, hi)
    bound = endpoints(value, p, q, lo, hi, limits)
    print("verified lower bound in millionths", bound * 10**6 // DEN, flush=True)
    return bound


def cut_link(k, c, s, cap=450):
    """Test one link in an arbitrary coordinate half-space containing both endpoint cells."""
    assert 0 <= k < 4 and 0 <= c < 4 and s in (-1, 1)

    def contained(f):
        return f[c] >= 0 if s < 0 else f[c] + (c in f[4:]) <= 1 + 2 * (c == k)

    g = Geometry((k, (k + 1) % 4))
    g.core()
    g.sides()
    g.raw = g.raw[:1]
    g.faces = {f for f in g.faces if contained(f)}
    targets = {450: 243, 400: 261}
    bound = checked(g, [(ORIGIN, k)], [1], [0], [0], [cap], prices(g.faces, contained))
    assert 100 * bound >= targets[cap] * DEN, (k, c, s, cap, bound)
    return bound


def endpoints(value, p, q, lower, upper, limits):
    # The correction p*r-q*r^2 is increasing for q<0 and otherwise
    # concave. Its minimum is always at an endpoint.
    assert type(value) is int and len(lower) == len(upper) == len(p) == len(q) == len(
        limits
    )
    assert all(type(v) is int for v in lower + upper)
    assert all(0 <= 100 * a <= SCALE * limit for a, limit in zip(p, limits))
    assert all(0 <= l <= u <= 1000 for l, u in zip(lower, upper))
    bound = value + sum(
        min(t * (a * 1000 - b * t) for t in (l, u))
        for a, b, l, u in zip(p, q, lower, upper)
    ) * (DEN // (SCALE * 10**6))
    assert type(bound) is int and DEN % (SCALE * 10**6) == 0
    return bound


def boxes(plane, four_cells=False):
    if four_cells:
        for l, u in [(28, 400), (400, 650)]:
            for j in range(4):
                upper = [1000] * 4
                upper[j] = u
                yield [l] * 4, upper, 0
        yield [650] * 4, [1000] * 4, 0
        return
    # First at least two lengths at most .6, then one, then all above.
    for i, j in combinations(range(4), 2):
        upper = [1000] * 4
        upper[i] = upper[j] = 600
        yield [193] * 4, upper, 0
    for i in range(4):
        lower = [600] * 4
        upper = [1000] * 4
        lower[i] = 193
        upper[i] = 600
        yield lower, upper, 3 if (plane, i) == ((2, 3), 3) else 1
    # In the next range choose a shortest edge.
    for i in range(4):
        if plane == (2, 3) and i in (0, 3):
            cuts = [(600, 720, 1), (720, 850, 3)]
        else:
            cuts = [(600, 850, 3)]
        for lo, hi, level in cuts:
            upper = [1000] * 4
            upper[i] = hi
            yield [lo] * 4, upper, level
    yield [850] * 4, [1000] * 4, 4


def cover(cases, low=193):
    # Simple independent coverage check on all grid cells.
    cuts = sorted({low, 1000} | {v for a, b, _ in cases for v in a + b})
    assert cuts[0] == low and cuts[-1] == 1000
    for cell in product(list(pairwise(cuts)), repeat=4):
        assert any(
            all(a <= x and y <= b for a, b, (x, y) in zip(lower, upper, cell))
            for lower, upper, _ in cases
        )


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions for certificate checks")
    parser = argparse.ArgumentParser(description=__doc__)
    planes = {str(i) + str(j): (i, j) for i, j in combinations(range(4), 2)}
    parser.add_argument("--plane", choices=planes)
    parser.add_argument("--case", type=int)
    parser.add_argument("--cells", action="store_true")
    parser.add_argument("--cut", action="store_true")
    args = parser.parse_args()
    if args.cut:
        args.cells = True
        if not args.plane:
            for k, c, s in product(range(4), range(4), (-1, 1)):
                print("half-space", k, c, s, flush=True)
                cut_link(k, c, s)
    if args.case is not None and not args.plane:
        parser.error("--case requires --plane")
    for ij in [planes[args.plane]] if args.plane else planes.values():
        cases = list(boxes(ij, args.cells))
        cover(cases, 28 if args.cells else 193)
        if args.case is not None and args.case not in range(len(cases)):
            parser.error(f"select a case from 0 to {len(cases) - 1}")
        for k, (a, b, level) in enumerate(cases):
            if args.case is not None and k != args.case:
                continue
            print("plane", ij, "case", k, a, b, flush=True)
            attempt(ij, a, b, level, args.cells, args.cut)


if __name__ == "__main__":
    main()
