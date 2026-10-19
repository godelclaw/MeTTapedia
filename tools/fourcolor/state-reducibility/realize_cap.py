"""Realize three-coloured caps by cubic plane maps with actual ribbon states.

Plane arc insertion, contact creation, medial conversion and vertex refinement
are checked at every step. This is a constructive program, not a Lean proof.
The structural interpretation appears in p2-classification.txt.
"""
from collections import deque
from itertools import combinations
import copy

from ribbon import face_components
from reducers import Patch


class Diagram:
    def __init__(self, k=12):
        self.rot = {v: [] for v in range(k)}
        self.mate, self.owner, self.curve = {}, {}, {}
        self.nd = 0
        self.k = k
        self.forward = []
        for v in range(k):
            self.forward.append(self.add_edge(v, (v+1) % k, -1))
        for v in range(k):
            self.rot[v] = [self.mate[self.forward[(v-1) % k]], self.forward[v]]
        self.arc_colours = {}

    def vertex(self):
        v = max(self.rot, default=-1)+1
        self.rot[v] = []
        return v

    def add_edge(self, a, b, curve):
        d, t = self.nd, self.nd+1
        self.nd += 2
        self.mate[d], self.mate[t] = t, d
        self.owner[d], self.owner[t] = a, b
        self.curve[d] = self.curve[t] = curve
        self.rot[a].append(d)
        self.rot[b].append(t)
        return d

    def remove(self, d):
        t = self.mate[d]
        for x in (d, t):
            self.rot[self.owner[x]].remove(x)
            del self.owner[x], self.curve[x]
        del self.mate[d], self.mate[t]

    def faces(self):
        rows, where = [], {}
        for start in self.mate:
            if start in where:
                continue
            d, row = start, []
            while d not in where:
                where[d] = len(rows)
                row.append(d)
                t = self.mate[d]
                r = self.rot[self.owner[t]]
                d = r[(r.index(t)+1) % len(r)]
            assert d == start
            rows.append(row)
        return rows, where

    def validate(self):
        assert set(self.mate) == {d for ds in self.rot.values() for d in ds}
        assert all(self.mate[self.mate[d]] == d for d in self.mate)
        assert all(self.owner[d] == v for v, ds in self.rot.items() for d in ds)
        seen = {next(iter(self.rot))}
        queue = list(seen)
        for v in queue:
            for d in self.rot[v]:
                w = self.owner[self.mate[d]]
                if w not in seen:
                    seen.add(w)
                    queue.append(w)
        assert seen == set(self.rot)
        faces, _ = self.faces()
        assert len(self.rot)-len(self.mate)//2+len(faces) == 2, (
            len(self.rot), len(self.mate)//2, len(faces))

    def split(self, d):
        t = self.mate[d]
        a, b, c = self.owner[d], self.owner[t], self.curve[d]
        ia, ib = self.rot[a].index(d), self.rot[b].index(t)
        self.remove(d)
        q = self.vertex()
        x, y = self.add_edge(a, q, c), self.add_edge(q, b, c)
        for v, new, index in ((a, x, ia), (b, self.mate[y], ib)):
            self.rot[v].remove(new)
            self.rot[v].insert(index, new)
        return q, self.mate[x], y

    def dual_path(self, starts, finishes, colour):
        _, where = self.faces()
        parent = {f: None for f in starts}
        queue = deque(starts)
        target = next((f for f in starts if f in finishes), None)
        byface = {}
        for d in self.mate:
            if self.curve[d] < 0 or self.arc_colours[self.curve[d]] == colour:
                continue
            byface.setdefault(where[d], []).append(d)
        while queue and target is None:
            f = queue.popleft()
            for d in byface.get(f, ()):
                g = where[self.mate[d]]
                if g in parent:
                    continue
                parent[g] = f, d
                queue.append(g)
                if g in finishes:
                    target = g
                    break
        assert target is not None, ('Same-colour separation', starts, finishes, colour)
        path = []
        while parent[target] is not None:
            target, d = parent[target]
            path.append(d)
        return target, path[::-1]

    def insert_arc(self, a, b, index, colour):
        self.arc_colours[index] = colour
        _, where = self.faces()
        _, path = self.dual_path({where[self.forward[a]]},
                                 {where[self.forward[b]]}, colour)
        crosses = [self.split(d) for d in path]
        nodes = [a]+[q for q, _, _ in crosses]+[b]
        segments = [self.add_edge(u, v, index) for u, v in zip(nodes, nodes[1:])]
        for v, new in ((a, segments[0]), (b, self.mate[segments[-1]])):
            self.rot[v].remove(new)
            self.rot[v].insert(self.rot[v].index(self.forward[v]), new)
        for j, (q, to_before, to_after) in enumerate(crosses):
            self.rot[q] = [to_before, self.mate[segments[j]], to_after, segments[j+1]]
        self.validate()

    def contacts(self):
        result = set()
        for v, ds in self.rot.items():
            if v < self.k:
                continue
            assert len(ds) == 4
            ids = [self.curve[d] for d in ds]
            assert ids[0] == ids[2] and ids[1] == ids[3] and ids[0] != ids[1]
            assert self.arc_colours[ids[0]] != self.arc_colours[ids[1]]
            result.add(tuple(sorted((ids[0], ids[1]))))
        return result

    def finger(self, d, e):
        """Two Reidemeister-II crossings, preserving both existing curves."""
        _, where = self.faces()
        assert where[d] == where[e]
        assert self.arc_colours[self.curve[d]] != self.arc_colours[self.curve[e]]
        t, f = self.mate[d], self.mate[e]
        a, b, c, z = map(self.owner.__getitem__, (d, t, e, f))
        dc, ec = self.curve[d], self.curve[e]
        old = {v: list(self.rot[v]) for v in {a, b, c, z}}
        self.remove(d)
        self.remove(e)
        p, q = self.vertex(), self.vertex()
        ap = self.add_edge(a, p, dc)
        pq = self.add_edge(p, q, dc)
        qb = self.add_edge(q, b, dc)
        cq = self.add_edge(c, q, ec)
        qp = self.add_edge(q, p, ec)
        pz = self.add_edge(p, z, ec)
        replace = {d: ap, t: self.mate[qb], e: cq, f: self.mate[pz]}
        for v, ds in old.items():
            self.rot[v] = [replace.get(x, x) for x in ds]
        self.rot[p] = [self.mate[ap], pz, pq, self.mate[qp]]
        self.rot[q] = [self.mate[pq], self.mate[cq], qb, qp]
        self.validate()

    def make_contact(self, i, j):
        for step in range(200):
            if tuple(sorted((i, j))) in self.contacts():
                return step
            _, where = self.faces()
            starts = {}
            finishes = {}
            for d in self.mate:
                if self.curve[d] == i:
                    starts.setdefault(where[d], d)
                if self.curve[d] == j:
                    finishes.setdefault(where[d], d)
            initial, path = self.dual_path(set(starts), set(finishes), self.arc_colours[i])
            self.finger(starts[initial], path[0] if path else finishes[initial])
        raise AssertionError(('Finger failed to progress', i, j))

    def add_circle(self, index, colour):
        """Insert a small closed curve across an existing curve twice."""
        d = next(d for d in self.mate if self.curve[d] >= 0)
        t = self.mate[d]
        a, b, old_curve = self.owner[d], self.owner[t], self.curve[d]
        assert self.arc_colours[old_curve] != colour
        self.arc_colours[index] = colour
        old = {v: list(self.rot[v]) for v in {a, b}}
        self.remove(d)
        p, q = self.vertex(), self.vertex()
        ap, pq, qb = (self.add_edge(a, p, old_curve),
                      self.add_edge(p, q, old_curve), self.add_edge(q, b, old_curve))
        first = self.add_edge(p, q, index)
        second = self.add_edge(p, q, index)
        replace = {d: ap, t: self.mate[qb]}
        for v, ds in old.items():
            self.rot[v] = [replace.get(x, x) for x in ds]
        self.rot[p] = [self.mate[ap], first, pq, second]
        self.rot[q] = [self.mate[pq], self.mate[first], qb, self.mate[second]]
        self.validate()

    def trace(self):
        for arc in self.arc_colours:
            ends = [v for v in range(self.k) if any(self.curve[d] == arc for d in self.rot[v])]
            if not ends:
                start = next(d for d in self.mate if self.curve[d] == arc)
                seen, d = set(), start
                while d not in seen:
                    seen.add(d)
                    t = self.mate[d]
                    r = self.rot[self.owner[t]]
                    assert len(r) == 4
                    d = r[(r.index(t)+2) % 4]
                    assert self.curve[d] == arc
                assert d == start
                assert 2*len(seen) == sum(c == arc for c in self.curve.values())
                continue
            assert len(ends) == 2
            a, b = ends
            d = next(d for d in self.rot[a] if self.curve[d] == arc)
            seen = set()
            while self.owner[self.mate[d]] >= self.k:
                assert d not in seen
                seen.add(d)
                t = self.mate[d]
                r = self.rot[self.owner[t]]
                d = r[(r.index(t)+2) % 4]
                assert self.curve[d] == arc
            assert self.owner[self.mate[d]] == b
            assert 2*(len(seen)+1) == sum(c == arc for c in self.curve.values())


def build(case):
    diagram = Diagram()
    colours = case['colours']
    fingers, inserted = 0, []
    for i in sorted(range(6), key=lambda i: (colours[i], i)):
        diagram.insert_arc(*case['matching'][i], i, colours[i])
        for j in inserted:
            if colours[i] != colours[j]:
                fingers += diagram.make_contact(i, j)
        inserted.append(i)
    if len(set(colours)) == 2:
        missing = next(iter({0, 1, 2}-set(colours)))
        diagram.add_circle(6, missing)
        for j in range(6):
            fingers += diagram.make_contact(6, j)
    diagram.validate()
    diagram.trace()
    assert len(diagram.contacts()) == sum(diagram.arc_colours[i] != diagram.arc_colours[j]
                                          for i, j in combinations(diagram.arc_colours, 2))
    return diagram, fingers


def source_labels(patch, case):
    boundary = [None]*12
    for (a, b), c in zip(case['matching'], case['colours']):
        boundary[a] = boundary[b] = c
    # The missing colour is just the third element of {0,1,2}.
    word = tuple(next(iter({0, 1, 2}-{boundary[2*i], boundary[2*i+1]}))
                 for i in range(6))
    field = patch.fields()[word]
    es = [(d, e) for d, e in enumerate(patch.mate) if d < e]
    at = {d: c for pair, c in zip(es, field) for d in pair}
    labels = [None]+boundary
    for v in range(patch.nv):
        labels.extend(at[3*v+(s+2) % 3] for s in range(3))
    for a, b, c, d in patch.ribbons():
        assert labels[a] != labels[b]
        assert {labels[a], labels[b]} == {labels[c], labels[d]}
    return labels


def sew_medial(diagram, patch, case):
    m = copy.deepcopy(diagram)
    for d in list(m.mate):
        if d in m.mate and m.curve[d] < 0:
            m.remove(d)
    endpoint = {i: m.rot[i][0] for i in range(12)}
    assert all(len(m.rot[i]) == 1 for i in range(12))
    colours = source_labels(patch, case)
    slots, occurrences = [], {}
    for entry in patch.ribbons():
        a, b, c, d = entry
        # The solver normalizes a spoke by swapping its internal side labels.
        # Undo that normalization when constructing the actual plane medial.
        if a <= 12:
            a, b, c, d = b, a, d, c
        ribbon = (a, b, c, d)
        v = m.vertex()
        slots.append((v, list(ribbon)))
        for j, label in enumerate(ribbon):
            occurrences.setdefault(label, []).append((v, j))
        m.rot[v] = [None]*4
    for label, places in occurrences.items():
        if label <= 12:
            assert len(places) == 1
            v, j = places[0]
            d = endpoint[label-1]
            m.owner[d] = v
            m.rot[v][j] = d
        else:
            assert len(places) == 2
            (v, i), (w, j) = places
            ident = max(m.arc_colours)+1
            m.arc_colours[ident] = colours[label]
            # add_edge appends, then replace the allocated slots.
            d = m.add_edge(v, w, ident)
            m.rot[v].remove(d)
            m.rot[w].remove(m.mate[d])
            m.rot[v][i], m.rot[w][j] = d, m.mate[d]
    for i in range(12):
        del m.rot[i]
    m.validate()
    return m, slots, colours


def black_graph(m, slots, patch):
    faces, where = m.faces()
    shading = {0: 0}
    queue = [0]
    for f in queue:
        for d in faces[f]:
            other = where[m.mate[d]]
            if other in shading:
                assert shading[other] != shading[f]
            else:
                shading[other] = 1-shading[f]
                queue.append(other)
    assert len(shading) == len(faces)
    black = shading[where[m.rot[slots[0][0]][1]]]
    assert all(shading[where[m.rot[v][j]]] == black
               for v, _ in slots for j in (1, 3))
    g = Diagram(0)
    g.rot = {f: [] for f in range(len(faces)) if shading[f] == black}
    halves = {}
    for v, ds in m.rot.items():
        selected = [d for d in ds if shading[where[d]] == black]
        assert len(selected) == 2
        d, t = selected
        e = g.add_edge(where[d], where[t], v)
        halves[v, d], halves[v, t] = e, g.mate[e]
    g.corner = {}
    for f in g.rot:
        # Boundary walks run opposite to primal vertex rotations. Reverse
        # them and retain the colour of the corresponding preceding corner.
        g.rot[f] = [halves[m.owner[d], d] for d in reversed(faces[f])]
        for i, d in enumerate(faces[f]):
            before = faces[f][(i-1) % len(faces[f])]
            g.corner[halves[m.owner[d], d]] = m.arc_colours[m.curve[before]]
    ports = [None]*6
    original_darts = {}
    internal_faces = set()
    for v, labels in slots:
        for j in (1, 3):
            a, b = labels[j-1:j+1]
            if a <= 12:
                assert b <= 12 and (a-1)//2 == (b-1)//2
                ports[(a-1)//2] = halves[v, m.rot[v][j]]
                original_darts[3*patch.nv+(a-1)//2] = halves[v, m.rot[v][j]]
            else:
                u, ca = divmod(a-13, 3)
                w, cb = divmod(b-13, 3)
                assert u == w
                side = next(i for i in range(3) if {i, (i-1) % 3} == {ca, cb})
                original_darts[3*u+side] = halves[v, m.rot[v][j]]
                internal_faces.add(where[m.rot[v][j]])
    assert len(internal_faces) == patch.nv
    assert all(len(g.rot[f]) == 3 for f in internal_faces)
    assert all(g.corner[d] != g.corner[ds[(i-1) % len(ds)]]
               for ds in g.rot.values() for i, d in enumerate(ds))
    g.validate()
    g.reducer_darts = original_darts
    assert_reducer_retained(g, patch, ports, internal_faces)
    return g, ports, internal_faces, {v for v, _ in slots}


def assert_reducer_retained(g, patch, ports, interior):
    correspondence = g.reducer_darts
    assert set(correspondence) == set(range(len(patch.mate)))
    for d, t in enumerate(patch.mate):
        assert g.mate[correspondence[d]] == correspondence[t]
        if d < 3*patch.nv:
            v = g.owner[correspondence[d]]
            assert v in interior and len(g.rot[v]) == 3
            ds = g.rot[v]
            assert ds[(ds.index(correspondence[d])+1) % 3] == correspondence[patch.turn(d)]
        else:
            assert correspondence[d] == ports[d-3*patch.nv]
            assert g.owner[correspondence[d]] not in interior


def refine(g, protected):
    while any(len(ds) != 3 for ds in g.rot.values()):
        v = next(v for v, ds in g.rot.items() if len(ds) != 3)
        assert v not in protected
        ds = g.rot[v]
        n = len(ds)
        assert n >= 2
        c = [g.corner[d] for d in ds]
        ear = next((i for i in range(n) if n > 3 and
                    len({c[(i-1) % n], c[i], c[(i+1) % n]}) == 3), None)
        if ear is not None:
            ds = ds[ear:]+ds[:ear]
            c = [g.corner[d] for d in ds]
            u = g.vertex()
            seam = g.add_edge(u, v, -2)
            g.rot[u] = [ds[0], ds[1], seam]
            g.rot[v] = [g.mate[seam]]+ds[2:]
            g.owner[ds[0]] = g.owner[ds[1]] = u
            g.corner[seam], g.corner[g.mate[seam]] = c[-1], c[1]
        else:
            assert n % 2 == 0 and len(set(c)) == 2
            missing = next(iter({0, 1, 2}-set(c)))
            us = [g.vertex() for _ in range(n)]
            es = [g.add_edge(us[i], us[(i+1) % n], -2) for i in range(n)]
            for i, u in enumerate(us):
                back = g.mate[es[(i-1) % n]]
                g.rot[u] = [ds[i], es[i], back]
                g.owner[ds[i]] = u
                g.corner[es[i]], g.corner[back] = missing, c[(i-1) % n]
            del g.rot[v]
        g.validate()
    assert all({g.corner[d] for d in ds} == {0, 1, 2} for ds in g.rot.values())


def extract(g, ports, interior, patch_edges):
    ids = {v: i for i, v in enumerate(sorted(g.rot))}
    label = {d: 1+3*ids[v]+s for v, ds in g.rot.items() for s, d in enumerate(ds)}
    parent = list(range(3*len(g.rot)+1))
    def root(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    def join(a, b):
        a, b = root(a), root(b)
        if a != b:
            parent[b] = a
    def sides(d):
        r = g.rot[g.owner[d]]
        return label[d], label[r[(r.index(d)-1) % 3]]
    full, outside = [], []
    labels = {label[x]: colour for x, colour in g.corner.items()}
    for d, t in g.mate.items():
        if d > t:
            continue
        a, b = sides(d)
        c, z = sides(t)
        assert labels[a] != labels[b]
        assert {labels[a], labels[b]} == {labels[c], labels[z]}
        if (g.corner[d], g.corner[g.rot[g.owner[d]][(g.rot[g.owner[d]].index(d)-1) % 3]]) == (
                g.corner[t], g.corner[g.rot[g.owner[t]][(g.rot[g.owner[t]].index(t)-1) % 3]]):
            bit = 1
        else:
            bit = 0
        full.append((a, b, c, z, bit))
        if g.curve[d] not in patch_edges:
            assert g.owner[d] not in interior and g.owner[t] not in interior
            outside.append((a, b, c, z, bit))
            for x, y in (((a, c), (b, z)) if bit else ((a, z), (b, c))):
                join(x, y)
    boundary = [a for d in ports for a in sides(d)]
    active = {label[d] for d in g.owner if g.owner[d] not in interior}
    groups = {r: [] for r in {root(a) for a in active}}
    for a in active:
        groups[root(a)].append(a)
    rows = sorted((tuple(i for i, a in enumerate(boundary) if root(a) == r), r)
                  for r in groups if any(root(a) == r for a in boundary))
    assert len(rows) == 6 and all(len(ends) == 2 for ends, _ in rows)
    closed = sorted(set(groups)-{r for _, r in rows})
    region = {r: i for i, (_, r) in enumerate(rows)}
    region.update({r: 6+i for i, r in enumerate(closed)})
    contacts = sorted({tuple(sorted((region[root(a)], region[root(b)])))
                       for a, b, _, _, _ in outside})
    corner_col = {label[d]: c for d, c in g.corner.items()}
    assert all(len({corner_col[a] for a in group}) == 1 for group in groups.values())
    initial = [None]*len(groups)
    for r, i in region.items():
        initial[i] = corner_col[groups[r][0]]
    assert all(initial[a] != initial[b] for a, b in contacts)
    # Independent full-state joining verifies every source face and side.
    edges = [x[:4] for x in full]
    state = sum(x[4] << i for i, x in enumerate(full))
    roots, adjacency = face_components(edges, state)
    assert all(a != b for a, b in adjacency)
    assert all(len({corner_col[a] for a in range(1, len(roots)) if roots[a] == r}) == 1
               for r in set(roots[1:]))
    return {'arcs': [list(a) for a, _ in rows], 'contacts': contacts,
            'colours': initial, 'closed': len(closed), 'source_vertices': len(g.rot),
            'source_state': hex(state)}


def replace_core(g, ports, interior, target):
    h = Diagram(0)
    h.nd = g.nd
    h.rot = {v: list(ds) for v, ds in g.rot.items() if v not in interior}
    h.owner = {d: v for v, ds in h.rot.items() for d in ds}
    h.curve = {d: g.curve[d] for d in h.owner}
    h.mate = {d: g.mate[d] for d in h.owner if d not in ports}
    assert all(t in h.owner for t in h.mate.values())
    h.corner = {d: g.corner[d] for d in h.owner}
    core = [h.vertex() for _ in range(target.nv)]
    darts = {}
    for v in core:
        for _ in range(3):
            d = h.nd
            h.nd += 1
            h.rot[v].append(d)
            h.owner[d], h.curve[d] = v, -3
            darts[len(darts)] = d
    n = target.nv
    for d, t in enumerate(target.mate):
        if d > t:
            continue
        a = ports[d-3*n] if d >= 3*n else darts[d]
        b = ports[t-3*n] if t >= 3*n else darts[t]
        h.mate[a], h.mate[b] = b, a
    h.validate()
    ribbons = []
    def sides(d):
        v = h.owner[d]
        i = h.rot[v].index(d)
        return 13+3*core.index(v)+i, 13+3*core.index(v)+(i-1) % 3
    for p, exterior in enumerate(ports):
        a, b = sides(h.mate[exterior])
        ribbons.append((2*p+2, 2*p+1, b, a))
    for d, t in h.mate.items():
        if d < t and h.owner[d] in core and h.owner[t] in core:
            ribbons.append((*sides(d), *sides(t)))
    return h, core, ribbons


def bridgeless(g):
    entered, low, bridges = {}, {}, []

    def visit(v, parent):
        entered[v] = low[v] = len(entered)
        for d in g.rot[v]:
            if d == parent:
                continue
            t = g.mate[d]
            w = g.owner[t]
            if w not in entered:
                visit(w, t)
                low[v] = min(low[v], low[w])
                if low[w] > entered[v]:
                    bridges.append((d, t))
            else:
                low[v] = min(low[v], entered[w])

    visit(next(iter(g.rot)), None)
    return len(entered) == len(g.rot) and not bridges


def plane_four_colouring(g):
    """Integrate the actual source Tait field in the plane dual."""
    faces, where = g.faces()
    potential, queue = {0: 0}, [0]
    for f in queue:
        for d in faces[f]:
            r = g.rot[g.owner[d]]
            a, b = g.corner[d], g.corner[r[(r.index(d)-1) % 3]]
            missing = next(iter({0, 1, 2}-{a, b}))
            other = where[g.mate[d]]
            expected = potential[f] ^ (missing+1)
            if other in potential:
                assert potential[other] == expected
            else:
                potential[other] = expected
                queue.append(other)
    assert len(potential) == len(faces)
    assert all(potential[where[d]] != potential[where[g.mate[d]]] for d in g.mate)
    return potential


def realize_obstruction(patch, case, diagram, target, face_lengths):
    """Construct and validate the actual two sewn maps for one joint cap."""
    medial, slots, _ = sew_medial(diagram, patch, case)
    source, ports, interior, patch_edges = black_graph(medial, slots, patch)
    refine(source, interior)
    assert_reducer_retained(source, patch, ports, interior)
    cap = extract(source, ports, interior, patch_edges)
    assert plane_four_colouring(source)
    expected = {tuple(sorted((a, b))): c
                for (a, b), c in zip(case['matching'], case['colours'])}
    assert dict(zip(map(tuple, cap['arcs']), cap['colours'])) == expected
    larger, core, ribbons = replace_core(source, ports, interior, target)
    assert len(larger.rot)-len(source.rot) == target.nv-patch.nv > 0
    assert bridgeless(source) and bridgeless(larger)
    faces, _ = larger.faces()
    assert sorted(len(f) for f in faces
                  if all(larger.owner[d] in core for d in f)) == face_lengths
    contacts = [pair for pair in cap['contacts'] if max(pair) < 6]
    assert set(contacts) == {(a, b) for a, b in combinations(range(6), 2)
                             if cap['colours'][a] != cap['colours'][b]}
    if len(set(cap['colours'][:6])) == 2:
        # Retain an actual closed circle of the missing colour, adjacent to
        # every arc, to make the three-part rigidity argument valid.
        missing = next(iter({0, 1, 2}-set(cap['colours'][:6])))
        closed = next(j for j in range(6, len(cap['colours']))
                      if cap['colours'][j] == missing
                      and all((i, j) in cap['contacts'] for i in range(6)))
        assert closed >= 6
        contacts += [(i, 6) for i in range(6)]
    data = {'target_ribbons': ribbons, 'arcs': cap['arcs'],
            'outside_adjacency': contacts,
            'outside_three_colouring': cap['colours'][:6]}
    return data, source, larger, cap
