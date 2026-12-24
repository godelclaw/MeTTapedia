"""An exterior on which compatible pairs have no common triple.

The three seven-spoke fillings share vertices 0 through 10. Only
their private centres and six petals each are distinct. The combined
constraints express simultaneous extension, with no planarity claim
for the union. The three individual completions are plane spheres.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from pathlib import Path
from struct import iter_unpack, unpack_from
import subprocess

import networkx as nx

from circuit import AND, LEFT, NOT, RIGHT, Terms
from layer_laws import Law
from readback import require
from replay import HERE, produce, rejected, verify


RIM = (0, 1, 3, 4, 6, 7, 9)
SHAPES = ('556655', '556556', '655655')


def exterior():
    return ([(i, (i+1) % 10) for i in range(10)] +
            [(1, 3), (4, 6), (7, 9)] + [(10, i) for i in RIM])


def interior(j):
    hub = 11 + 7*j
    ring = [0] + list(range(hub+1, hub+7))
    edges = [(hub, v) for v in ring] + list(zip(ring, ring[1:]+[0]))
    t = 1
    for v, d in zip(ring[1:], SHAPES[j], strict=True):
        end = t + int(d)-4
        edges.extend((v, i) for i in range(t, end+1))
        t = end
    require(t == 9 and len(edges) == 28, 'arc width')
    return edges


def graph_edges():
    return exterior() + [e for j in range(3) for e in interior(j)]


class Triple(Law):
    def __init__(self, terms):
        super().__init__(terms, 'shared')
        diff = []
        for i, j in graph_edges():
            diff.append(self.any([self.xor(2+2*i+b, 2+2*j+b) for b in (0, 1)]))
        self.finish(diff)
        self.pair = terms.neg(terms.conjoin([self.sym(t) for t in diff[:-28]]))


def readback(blob):
    # Recover the 84 distinct projection paths of Terms(capacity=8).
    # Read each edge predicate directly from the final negated conjunction.
    end = 24 + 32*unpack_from('<Q', blob, 16)[0]
    goal = unpack_from('<QQQ', blob, end)[2]
    node = {z: (op, x, y) for z, op, x, y in iter_unpack('<4Q', blob[24+32*22:end])}

    def paths(root, n):
        if n == 1:
            return [root]
        return paths(root+(LEFT,), (n+1)//2)+paths(root+(RIGHT,), n//2)

    order = paths((0,), 42) + paths((1,), 42)
    path = {0: (0,), 1: (1,)}
    for z, (op, x, y) in node.items():
        if op in (LEFT, RIGHT):
            require(x == y and x in path, 'projection input')
            path[z] = path[x]+(op,)
    require(len(path) == len(set(path.values())) and set(order) <= set(path.values()), 'inputs')
    index = {z: order.index(t) for z, t in path.items() if t in order}

    def support(z):
        if z in index:
            return {index[z]}
        op, x, y = node[z]
        require(op == AND or (op == NOT and x == y), 'edge operator')
        return support(x) | support(y)

    def evaluate(z, values):
        if z in index:
            return values[index[z]]
        op, x, y = node[z]
        return not evaluate(x, values) if op == NOT else evaluate(x, values) and evaluate(y, values)

    def scan(z, edges):
        if len(edges) > 1:
            op, x, y = node[z]
            require(op == AND, 'conjunction')
            mid = (len(edges)+1)//2
            scan(x, edges[:mid])
            scan(y, edges[mid:])
            return
        i, j = edges[0]
        bits = [2*i, 2*i+1, 2*j, 2*j+1]
        require(support(z) == set(bits), 'wrong endpoints')
        for v in product((0, 1), repeat=4):
            require(evaluate(z, dict(zip(bits, v))) == (v[:2] != v[2:]), 'wrong edge')

    op, x, y = node[goal]
    require(op == NOT and x == y, 'negated conjunction')
    scan(x, graph_edges())


def proof(um, folder):
    folder.mkdir(parents=True)
    subprocess.run(['make', '-s', '-f', 'Makefile', '-f', HERE / 'native.mk',
                    f'SRC={HERE}', f'OUT={folder}', folder / 'lift', 'build-axioms',
                    'check-solution', 'build/four-color/independent-check',
                    'sat/cadical/build/cadical'], cwd=um, check=True)
    subprocess.run([um / 'build-axioms', '--fragment', 'bool', folder / 'base.umd'], check=True)
    terms = Terms((folder / 'base.umd').read_bytes(), capacity=8)
    claim = Triple(terms)
    raw = terms.dump(claim.goal)
    readback(raw)
    (folder / 'challenge.umd').write_bytes(raw)
    claim.export(folder)
    sat = subprocess.run([um / 'sat/cadical/build/cadical', '-q', '--lrat', '--no-binary',
                          'input.cnf', 'proof.lrat'], cwd=folder, capture_output=True)
    require(sat.returncode == 20, 'triple')
    path = folder / 'proof.ump'
    counts = produce([folder / 'lift', folder / 'challenge.umd', folder / 'circuit',
                      folder / 'proof.lrat', path])
    print(counts, verify(um, folder, path))
    print(len(subprocess.check_output(['zstd', '-q', '-3', '-T1', '-c', path])), 'zstd bytes')
    broken = folder / 'pair'
    broken.mkdir()
    (broken / 'challenge.umd').write_bytes(terms.dump(claim.pair))
    rejected(um, broken, path)


def proper(g, colours):
    return set(g) == set(colours) and set(colours.values()) <= set(range(4)) and all(
        colours[i] != colours[j] for i, j in g.edges())


def extend(g, colours):
    if len(colours) == len(g):
        return colours if proper(g, colours) else None
    options = {i: set(range(4)) - {colours[j] for j in g[i] if j in colours}
               for i in g if i not in colours}
    v = min(options, key=lambda i: (len(options[i]), -g.degree(i), i))
    for c in sorted(options[v]):
        result = extend(g, {**colours, v: c})
        if result is not None:
            return result
    return None


def attach(g):
    ico = nx.icosahedral_graph()
    tri = (0, 1, min(set(ico[0]) & set(ico[1])))
    require(ico.subgraph(tri).size() == 3, 'icosahedral face')
    for j, face in enumerate(((1, 2, 3), (4, 5, 6), (7, 8, 9), (0, 1, 10))):
        require(g.subgraph(face).size() == 3, 'exterior face')
        labels = dict(zip(tri, face, strict=True))
        labels.update({x: 32+9*j+i for i, x in enumerate(sorted(set(ico)-set(tri)))})
        g.add_edges_from((labels[i], labels[k]) for i, k in ico.edges())


def fillings(g, raised):
    for j, pattern in enumerate(SHAPES):
        h = g.copy()
        h.add_edges_from(interior(j))
        hub = 11+7*j
        require(h.degree(hub) == 7 and all(h.degree(hub+i) == int(c)
                for i, c in enumerate(pattern, 1)), 'wrong interior degrees')
        require(nx.check_planarity(h)[0] and h.size() == 3*len(h)-6, 'sphere')
        if raised:
            require(len(h) == 54 and min(dict(h.degree()).values()) >= 5, 'minimum degree')
        yield h


def check_pairs(g, raised):
    spheres = list(fillings(g, raised))
    start = dict(enumerate(map(int, '01020212013')))
    require(proper(g.subgraph(start), start), 'initial exterior')
    base = extend(g, start)
    require(base is not None, 'insertion')
    for target, steps in [
        ('101', []),
        ('110', [(0, 1, {0, 1, 2, 8, 9})]),
        ('011', [(1, 2, {1, 3}), (0, 2, {4, 5})]),
    ]:
        current = base.copy()
        for a, b, projected in steps:
            part = g.subgraph(i for i, c in current.items() if c in (a, b))
            changed = nx.node_connected_component(part, min(projected))
            require(changed & set(start) == projected, 'component projection')
            for i in changed:
                current[i] ^= a ^ b
            require(proper(g, current), 'invalid switch')
        actual = ''.join(str(int(extend(h, current) is not None)) for h in spheres)
        require(actual == target, 'wrong pair')
        print(len(spheres[0]), 'vertices,', len(steps), 'switches,', target)


def controls():
    g = nx.Graph(exterior())
    check_pairs(g, False)
    spheres = list(fillings(g, False))
    totals = Counter()
    both = set()
    # Fix the colours of the triangle 0,1,10. The other
    # five rim vertices avoid colour 3. Each ear has two choices.
    for values in product(range(3), repeat=5):
        row = dict(zip(RIM, (0, 1, *values), strict=True))
        row[10] = 3
        if not proper(g.subgraph(row), row):
            continue
        choices = [set(range(4))-{row[i-1], row[i+1]} for i in (2, 5, 8)]
        for ears in product(*choices):
            colours = {**row, **dict(zip((2, 5, 8), ears, strict=True))}
            require(proper(g, colours), 'exterior')
            profile = ''.join(str(int(extend(h, colours) is not None)) for h in spheres)
            totals[profile] += 1
            if profile.endswith('11'):
                both.add(''.join(str(colours[i]) for i in range(10)))
    require(both == {'0102102102', '0102132102'}, 'joint B and C boundary')
    require(totals == {'000': 110, '100': 20, '010': 15, '001': 15,
                       '110': 3, '101': 3, '011': 2}, 'extension counts')
    print('exterior colours up to palette', dict(sorted(totals.items())))
    attach(g)
    check_pairs(g, True)


if __name__ == '__main__':
    args = ArgumentParser(description=__doc__)
    args.add_argument('um', type=Path)
    args.add_argument('output', type=Path)
    ns = args.parse_args()
    controls()
    proof(ns.um.resolve(), ns.output.resolve())
