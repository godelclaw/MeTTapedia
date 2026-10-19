"""Ribbon-state construction, search and independent witness verification.

Each ordered edge (a,b,c,d) has the two side-pairings (a,d)(b,c) and
(a,c)(b,d). These are actual strands and face components, not just counts.
The input conventions follow Baldridge--McCarty arXiv:2412.18558v1.
"""
from __future__ import annotations

from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product


# ProofCode2-ColoredCapsOnReducer.nb: two vertices and a bypass edge.
BIRKHOFF_REDUCER = (
    (2, 1, 12, 11), (4, 3, 14, 13), (6, 5, 13, 15),
    (8, 7, 16, 18), (10, 9, 18, 17), (15, 14, 17, 16),
)

# Independently transcribed from the labelled AppendixBuildALoop.pdf.
# There are 12 trivalent vertices, 15 internal edges and 6 boundary spokes.
BIRKHOFF_DIAMOND = (
    (2, 1, 15, 14), (4, 3, 21, 20), (6, 5, 27, 26),
    (8, 7, 48, 47), (10, 9, 41, 40), (12, 11, 35, 34),
    (14, 13, 18, 17), (17, 16, 19, 21), (20, 19, 22, 24),
    (24, 23, 25, 27), (26, 25, 46, 48), (47, 46, 45, 44),
    (44, 43, 42, 41), (40, 42, 38, 37), (37, 39, 36, 35),
    (34, 36, 13, 15), (18, 16, 30, 28), (29, 28, 39, 38),
    (22, 23, 31, 32), (33, 31, 45, 43), (30, 29, 33, 32),
)


def validate_patch(edges, boundary=12):
    counts = Counter(label for edge in edges for label in edge)
    top = max(counts)
    assert set(counts) == set(range(1, top+1))
    assert (top - boundary) % 3 == 0
    assert all(counts[i] == (1 if i <= boundary else 2) for i in counts)
    for a, b, c, d in edges:
        for x, y in ((a, b), (c, d)):
            if x <= boundary or y <= boundary:
                assert x <= boundary and y <= boundary
                assert (x-1)//2 == (y-1)//2 and x != y
            else:
                assert (x-boundary-1)//3 == (y-boundary-1)//3 and x != y
    return {'vertices': (top-boundary)//3, 'edges': len(edges),
            'spokes': boundary//2, 'state_space': 1 << len(edges)}


def face_components(edges, state, arcs=()):
    """Join literal strand endpoints, then retain actual edge-side adjacency."""
    if not 0 <= state < 1 << len(edges):
        raise ValueError('State mask outside its edge cube.')
    parent = list(range(max(max(edge) for edge in edges)+1))

    def root(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    def join(a, b):
        a, b = root(a), root(b)
        if a != b:
            parent[max(a, b)] = min(a, b)

    for bit, (a, b, c, d) in enumerate(edges):
        for x, y in (((a, c), (b, d)) if state >> bit & 1
                     else ((a, d), (b, c))):
            join(x, y)
    for a, b in arcs:
        join(a+1, b+1)
    roots = tuple(root(a) for a in range(len(parent)))
    adjacency = {tuple(sorted((roots[a], roots[b]))) for a, b, _, _ in edges}
    return roots, adjacency


def three_extends(edges, state, arcs, word):
    roots, adjacency = face_components(edges, state, arcs)
    if any(a == b for a, b in adjacency):
        return False
    fixed = {}
    for (a, _), colour in zip(arcs, word):
        face = roots[a+1]
        if face in fixed and fixed[face] != colour:
            return False
        fixed[face] = colour
    free = sorted({a for pair in adjacency for a in pair} - fixed.keys())
    for extras in product(range(3), repeat=len(free)):
        colours = fixed | dict(zip(free, extras))
        if all(colours[a] != colours[b] for a, b in adjacency):
            return True
    return False


class CornerSolver:
    """Exact constraint search over the 24 proper corner triples per vertex.

    Across an edge, its unordered pair of side colours agrees at both ends.
    Such an assignment uniquely determines a twist bit. Conversely every
    properly coloured state gives one of these assignments. Search therefore
    covers the entire edge cube without materializing its exponentially many
    uncoloured states. Returned witnesses are checked by strand tracing below.
    """

    def __init__(self, edges, boundary=12):
        self.geometry = validate_patch(edges, boundary)
        self.edges, self.boundary = edges, boundary
        self.triples = tuple(permutations(range(4), 3))
        self.pairs = tuple(combinations(range(4), 2))
        self.pair_id = {p: i for i, p in enumerate(self.pairs)}
        self.support = tuple(tuple(sum(1 << i for i, c in enumerate(self.triples)
                             if tuple(sorted(c[j] for j in range(3)
                                             if j != side)) == pair)
                                   for pair in self.pairs) for side in range(3))

        def endpoint(a, b):
            if a <= boundary:
                return 'port', a-1, b-1
            v, ca = divmod(a-boundary-1, 3)
            w, cb = divmod(b-boundary-1, 3)
            assert v == w and ca != cb
            return 'vertex', v, 3-ca-cb

        self.ends = tuple((endpoint(a, b), endpoint(c, d))
                          for a, b, c, d in edges)
        self.internal = tuple((a[1], a[2], b[1], b[2]) for a, b in self.ends
                              if a[0] == b[0] == 'vertex')
        self.visits = 0

    @lru_cache(None)
    def pair_values(self, side, domain):
        return sum(1 << p for p, support in enumerate(self.support[side])
                   if domain & support)

    @lru_cache(None)
    def domain_for_pairs(self, side, pairs):
        return sum(support for p, support in enumerate(self.support[side])
                   if pairs >> p & 1)

    @lru_cache(None)
    def solve(self, boundary_colours):
        domains = [(1 << 24)-1] * self.geometry['vertices']
        for a, b in self.ends:
            if a[0] == b[0] == 'vertex':
                continue
            if a[0] != 'port':
                a, b = b, a
            if boundary_colours[a[1]] == boundary_colours[a[2]]:
                return None
            pair = tuple(sorted((boundary_colours[a[1]], boundary_colours[a[2]])))
            if b[0] == 'port':
                if pair != tuple(sorted((boundary_colours[b[1]], boundary_colours[b[2]]))):
                    return None
            else:
                domains[b[1]] &= self.support[b[2]][self.pair_id[pair]]

        def visit(ds):
            self.visits += 1
            changed = True
            while changed:
                if not all(ds):
                    return None
                changed = False
                for v, s, w, t in self.internal:
                    common = self.pair_values(s, ds[v]) & self.pair_values(t, ds[w])
                    vd = ds[v] & self.domain_for_pairs(s, common)
                    wd = ds[w] & self.domain_for_pairs(t, common)
                    if vd != ds[v] or wd != ds[w]:
                        ds[v], ds[w], changed = vd, wd, True
                    if not vd or not wd:
                        return None
            sizes = [d.bit_count() if d.bit_count() > 1 else 25 for d in ds]
            if not sizes or min(sizes) == 25:
                return ds
            v = sizes.index(min(sizes))
            choices = ds[v]
            while choices:
                bit = choices & -choices
                choices -= bit
                nxt = ds.copy()
                nxt[v] = bit
                result = visit(nxt)
                if result is not None:
                    return result
            return None

        solution = visit(domains)
        if solution is None:
            return None
        labels = [None] + list(boundary_colours)
        for domain in solution:
            labels.extend(self.triples[domain.bit_length()-1])
        state = 0
        for bit, (a, b, c, d) in enumerate(self.edges):
            assert labels[a] != labels[b]
            if labels[a] == labels[d] and labels[b] == labels[c]:
                continue
            assert labels[a] == labels[c] and labels[b] == labels[d]
            state |= 1 << bit
        return state, tuple(labels)


def verify_witness(edges, arcs, interactions, before, state, labels, *, max_changed=2):
    """Reconstruct all circles, edge inequalities and exterior arc changes."""
    roots, adjacency = face_components(edges, state, arcs)
    assert len(labels) == len(roots) and all(c in range(4) for c in labels[1:])
    colours = {}
    for label in range(1, len(roots)):
        face = roots[label]
        if face in colours:
            assert colours[face] == labels[label]
        colours[face] = labels[label]
    assert all(colours[a] != colours[b] for a, b in adjacency)
    after, changed = [], []
    for i, (a, b) in enumerate(arcs):
        assert labels[a+1] == labels[b+1]
        colour = labels[a+1]
        after.append(colour)
        if colour != before[i]:
            assert colour == 3
            changed.append(i)
    assert max_changed is None or len(changed) <= max_changed
    for bit, (i, j) in enumerate(combinations(range(len(arcs)), 2)):
        if interactions >> bit & 1:
            assert after[i] != after[j]
    return tuple(changed)


def find_extension(solver, arcs, interactions, before, *, max_changed=2):
    pairs = tuple(combinations(range(len(arcs)), 2))
    limit = len(arcs) if max_changed is None else max_changed
    for count in range(limit+1):
        for changed in combinations(range(len(arcs)), count):
            after = tuple(3 if i in changed else c for i, c in enumerate(before))
            if any((interactions >> bit & 1) and after[i] == after[j]
                   for bit, (i, j) in enumerate(pairs)):
                continue
            boundary = [None] * (2*len(arcs))
            for colour, (a, b) in zip(after, arcs):
                boundary[a] = boundary[b] = colour
            result = solver.solve(tuple(boundary))
            if result is not None:
                state, labels = result
                assert verify_witness(solver.edges, arcs, interactions, before,
                                      state, labels, max_changed=max_changed) == changed
                return result
    return None
