"""Small cubic disk patches with ordered ports and exact Tait witnesses.

The six-port classification used by decide_p2.py is explained in
p2-classification.txt. Representatives preserve boundary Tait feasibility;
their count is not a claim to count every embedded graph isomorphism class.
"""
from collections import deque
from functools import lru_cache
from itertools import combinations, product


class Patch:
    def __init__(self, mate, k=6):
        self.mate = tuple(mate)
        self.k = k
        self.nv = (len(mate)-k)//3
        assert self.nv >= 0 and 3*self.nv+k == len(mate)
        assert all(0 <= w < len(mate) and mate[w] == d and w != d
                   for d, w in enumerate(mate))

    def turn(self, d):
        return 3*(d//3)+(d+1) % 3 if d < 3*self.nv else d

    def canonical(self):
        n, k = self.nv, self.k
        new = {3*n+p: 3*n+p for p in range(k)}
        assigned, todo = {}, deque()

        def assign(d):
            if d >= 3*n or d//3 in assigned:
                return
            v = len(assigned)
            assigned[d//3] = v
            for j in range(3):
                new[d] = 3*v+j
                todo.append(d)
                d = self.turn(d)

        for p in range(k):
            assign(self.mate[3*n+p])
            while todo:
                assign(self.mate[todo.popleft()])
        if len(assigned) != n:
            return None
        mate = [None]*len(self.mate)
        for d, e in new.items():
            mate[e] = new[self.mate[d]]
        return Patch(mate, k)

    def admitted(self):
        n, k = self.nv, self.k
        if any(d//3 == w//3 for d, w in enumerate(self.mate)
               if d < 3*n and w < 3*n):
            return False
        components, seen = [], set()
        for r in range(3*n+k):
            if r in seen:
                continue
            part, queue = {r}, [r]
            for d in queue:
                for e in (self.mate[d], self.turn(d)):
                    if e not in part:
                        part.add(e)
                        queue.append(e)
            seen |= part
            ports = sorted(d-3*n for d in part if d >= 3*n)
            if len(ports) < 2:
                return False
            faces, used = [], set()
            for start in sorted(part):
                if start in used:
                    continue
                d, face = start, []
                while d not in used:
                    used.add(d)
                    face.append(d)
                    d = self.turn(self.mate[d])
                assert d == start
                faces.append(face)
            vertices = len({d//3 for d in part if d < 3*n})+len(ports)
            if vertices-len(part)//2+len(faces) != 2:
                return False
            outer = [f for f in faces if any(d >= 3*n for d in f)]
            if len(outer) != 1:
                return False
            order = [d-3*n for d in outer[0] if d >= 3*n]
            at = order.index(min(order))
            if order[at:]+order[:at] != ports:
                return False
            components.append(set(ports))
        for a, b in combinations(components, 2):
            for p, r in combinations(sorted(a), 2):
                if 0 < sum(p < q < r for q in b) < len(b):
                    return False
        return True

    def ribbons(self):
        n, k = self.nv, self.k

        def sides(d):
            if d >= 3*n:
                p = d-3*n
                return 2*p+2, 2*p+1
            return 2*k+d+1, 2*k+3*(d//3)+(d+2) % 3+1

        edges = []
        for d, e in enumerate(self.mate):
            if d > e:
                continue
            a, b = sides(d)
            c, f = sides(e)
            if d >= 3*n or e >= 3*n:
                if d < 3*n:
                    a, b, c, f = c, f, a, b
                if c > 2*k:
                    c, f = f, c
            edges.append((a, b, c, f))
        return tuple(edges)

    def children(self):
        """The two noncrossing edge-deletion/suppression operations."""
        n = self.nv
        for x, y in enumerate(self.mate[:3*n]):
            if y >= 3*n or x >= y or x//3 == y//3:
                continue
            removed = {3*(x//3)+j for j in range(3)} | {3*(y//3)+j for j in range(3)}
            a, c = self.turn(x), self.turn(y)
            b, d = self.turn(a), self.turn(c)
            for pairs in (((a, b), (c, d)), ((a, d), (b, c))):
                repair = {u: v for u, v in pairs for u, v in ((u, v), (v, u))}
                remaining = [z for z in range(3*n+self.k) if z not in removed]
                new_id = {z: i for i, z in enumerate(remaining)}
                mate, covered = [], set()
                for z in remaining:
                    other, visited = self.mate[z], set()
                    while other in removed:
                        assert other not in visited
                        visited.add(other)
                        covered.add(other)
                        other = repair[other]
                        covered.add(other)
                        other = self.mate[other]
                    mate.append(new_id[other])
                if covered != {a, b, c, d}:
                    continue
                out = Patch(mate, self.k).canonical()
                if out is not None and out.admitted():
                    yield out

    @lru_cache(None)
    def fields(self):
        n, k = self.nv, self.k
        edges = [(d, e) for d, e in enumerate(self.mate) if d < e]
        used, colours, result = [set() for _ in range(n)], [None]*len(edges), {}
        port_edges = {p: next(i for i, edge in enumerate(edges) if 3*n+p in edge)
                      for p in range(k)}

        def choices(i):
            d, e = edges[i]
            return {0, 1, 2}-(used[d//3] if d < 3*n else set())-(
                used[e//3] if e < 3*n else set())

        def visit(left):
            if not left:
                word = tuple(colours[port_edges[p]] for p in range(k))
                result.setdefault(word, tuple(colours))
                return
            i = min(left, key=lambda j: len(choices(j)))
            d, e = edges[i]
            for colour in sorted(choices(i)):
                colours[i] = colour
                if d < 3*n:
                    used[d//3].add(colour)
                if e < 3*n:
                    used[e//3].add(colour)
                visit(left-{i})
                if d < 3*n:
                    used[d//3].remove(colour)
                if e < 3*n:
                    used[e//3].remove(colour)
                colours[i] = None

        visit(set(range(len(edges))))
        return result


@lru_cache(None)
def trees(leaves):
    if leaves == 1:
        return (None,)
    return tuple((a, b) for s in range(1, leaves)
                 for a in trees(s) for b in trees(leaves-s))


def compositions(n, k):
    if k == 1:
        if n >= 1:
            yield (n,)
        return
    for i in range(1, n-k+2):
        for rest in compositions(n-i, k-1):
            yield (i,)+rest


class Builder:
    def __init__(self):
        self.nv, self.ports, self.mate = 0, 0, {}

    def vertex(self):
        v = self.nv
        self.nv += 1
        return v

    def link(self, a, b):
        assert a not in self.mate and b not in self.mate
        self.mate[a], self.mate[b] = b, a

    def leaf(self):
        p = -1-self.ports
        self.ports += 1
        return p

    def attach(self, entry, tree):
        if tree is None:
            self.link(entry, self.leaf())
            return
        v = self.vertex()
        self.link(entry, 3*v)
        self.attach(3*v+1, tree[0])
        self.attach(3*v+2, tree[1])

    def path(self, a, b, count):
        new = []
        for _ in range(count):
            v = self.vertex()
            new.append(v)
            self.link(a, 3*v)
            a = 3*v+1
        self.link(a, b)
        return new

    def build(self, flips=()):
        n, k = self.nv, self.ports

        def convert(d):
            if d < 0:
                return 3*n-1-d
            v, s = divmod(d, 3)
            return 3*v+((0, 2, 1)[s] if v in flips else s)

        mate = [None]*(3*n+k)
        for a, b in self.mate.items():
            mate[convert(a)] = convert(b)
        return Patch(mate, k)


def label_outer(p):
    n, k = p.nv, p.k
    seen, outer = set(), []
    for start in range(3*n+k):
        if start in seen:
            continue
        d, face = start, []
        while d not in seen:
            seen.add(d)
            if d >= 3*n:
                face.append(d-3*n)
            d = p.turn(p.mate[d])
        if face:
            outer.append(face)
    if len(outer) != 1 or len(outer[0]) != k:
        return
    for shift in range(k):
        permutation = {old: (i+shift) % k for i, old in enumerate(outer[0])}
        ids = {d: d if d < 3*n else 3*n+permutation[d-3*n]
               for d in range(3*n+k)}
        mate = [None]*len(p.mate)
        for d, e in enumerate(p.mate):
            mate[ids[d]] = ids[e]
        q = Patch(mate, k).canonical()
        if q is not None and q.admitted():
            yield q


def tree_patches(k):
    for tree in trees(k-1):
        b = Builder()
        root = b.leaf()
        b.attach(root, tree)
        yield from label_outer(b.build())


def core_patches(k, kind):
    if kind == 'cycle':
        cores = [(r,) for r in range(2, k+1)]
    else:
        assert kind in ('theta', 'dumbbell')
        cores = [(a, c, total-a-c) for total in range(1, k+1)
                 for a in range(total+1) for c in range(total-a+1)
                 if kind != 'dumbbell' or (a > 0 and c > 0)]
    for lengths in cores:
        t = lengths[0] if kind == 'cycle' else sum(lengths)
        base_nv = t if kind == 'cycle' else t+2
        for leaves in compositions(k, t):
            for forest in product(*(trees(x) for x in leaves)):
                b, attach = Builder(), []
                if kind == 'cycle':
                    for _ in range(t):
                        b.vertex()
                    for v in range(t):
                        b.link(3*v+1, 3*((v+1) % t))
                    attach = list(range(t))
                elif kind == 'theta':
                    b.vertex()
                    b.vertex()
                    for e, count in enumerate(lengths):
                        attach += b.path(e, 3+e, count)
                else:
                    b.vertex()
                    b.vertex()
                    attach += b.path(0, 1, lengths[0])
                    attach += b.path(3, 4, lengths[1])
                    attach += b.path(2, 5, lengths[2])
                assert b.nv == base_nv and len(attach) == t
                for v, tree in zip(attach, forest):
                    b.attach(3*v+2, tree)
                for orientations in product(range(2), repeat=base_nv):
                    p = b.build({i for i, flip in enumerate(orientations) if flip})
                    yield from label_outer(p)


def with_bypass(p, pair):
    n = p.nv
    active = sorted(set(range(6))-set(pair))
    ids = {d: d if d < 3*n else 3*n+active[d-3*n] for d in range(3*n+4)}
    mate = [None]*(3*n+6)
    for d, e in enumerate(p.mate):
        mate[ids[d]] = ids[e]
    mate[3*n+pair[0]], mate[3*n+pair[1]] = 3*n+pair[1], 3*n+pair[0]
    q = Patch(mate, 6).canonical()
    assert q is not None and q.admitted()
    return q


def simple_components():
    for ports in combinations(range(6), 3):
        if 0 not in ports:
            continue
        other = sorted(set(range(6))-set(ports))
        mate = [None]*12
        for v, group in enumerate((ports, other)):
            for i, p in enumerate(group):
                mate[3*v+i], mate[6+p] = 6+p, 3*v+i
        p = Patch(mate).canonical()
        if p.admitted():
            yield p

    def matchings(xs):
        if not xs:
            yield ()
            return
        for j in range(1, len(xs)):
            for rest in matchings(xs[1:j]+xs[j+1:]):
                yield ((xs[0], xs[j]),)+rest

    for matching in matchings(list(range(6))):
        mate = [None]*6
        for a, b in matching:
            mate[a], mate[b] = b, a
        p = Patch(mate)
        if p.admitted():
            yield p


def smaller_p2_representatives():
    patches, families = {}, {}

    def add(name, iterator):
        seen = set()
        for p in iterator:
            seen.add(p.mate)
            patches.setdefault(p.mate, p)
        families[name] = len(seen)

    add('connected_six_tree', tree_patches(6))
    add('connected_six_one_cycle', core_patches(6, 'cycle'))
    four = {}
    for iterator in (tree_patches(4), core_patches(4, 'cycle'),
                     core_patches(4, 'theta'), core_patches(4, 'dumbbell')):
        for p in iterator:
            four[p.mate] = p
    add('four_port_plus_bypass', (with_bypass(p, tuple(sorted((j, (j+1) % 6))))
                                for p in four.values() for j in range(6)))
    add('three_plus_three_and_three_bypasses', simple_components())
    return patches, families


def from_ribbons(edges, k=6):
    n = (max(max(e) for e in edges)-2*k)//3

    def endpoint(a, b):
        if a <= 2*k:
            return 3*n+(a-1)//2
        v, ca = divmod(a-2*k-1, 3)
        w, cb = divmod(b-2*k-1, 3)
        assert v == w
        side = next(i for i in range(3) if {i, (i-1) % 3} == {ca, cb})
        return 3*v+side

    mate = [None]*(3*n+k)
    for a, b, c, d in edges:
        x, y = endpoint(a, b), endpoint(c, d)
        assert mate[x] is None and mate[y] is None
        mate[x], mate[y] = y, x
    p = Patch(mate, k).canonical()
    assert p is not None and p.admitted()
    return p
