#!/usr/bin/env python3
"""Audit capped triangle-strip geometry and a failed joint trace transfer.

The generator constructs triangle chains and their complete prescribed-degree
free completions. The finite catalogue bridges retain every adjacency, cyclic
star and ordered ring. They are program evidence, separate from the Lean
witness and obstruction theorem. This is not a uniform reducibility proof.

The source mathematics is due to Robertson, Sanders, Seymour and Thomas;
Gonthier and Werner; and Chris Emery's Lean port. The existing pinned source
parser and program decoder are reused with their attribution. Original RSST
sources must be obtained separately and are never redistributed here.
"""

import argparse
from collections import Counter, deque
from copy import deepcopy
from functools import reduce
from hashlib import sha256
from itertools import product
import json
from operator import xor
from pathlib import Path
import re
import time

from configuration_map_isomorphism import (
    EXPECTED_HASHES, decode, inventory, isomorphism, records, verify_rows,
)
from diamond_coloring_alternatives import colorings, contracted, support
from probe_diamond_contract_family import geometry as diamond_geometry
from probe_diamond_joint_repair import check_closed

if not __debug__:
    raise SystemExit('Run without Python optimization: assertions are audit checks.')

ROOT = Path(__file__).resolve().parents[3]
LEAN = Path('lean/fourcolor-classical/MettapediaFourColor/TriangleStripTransportObstruction.lean')


def geometry(turns, fan=False):
    """Complete an oriented triangle chain with its prescribed degrees."""
    boundary = [0, 1, 2]
    faces = [[0, 1, 2]]
    active = (1, 2)
    for fresh in range(3, len(turns) + 4):
        u, v = active
        assert boundary[(boundary.index(u) + 1) % len(boundary)] == v
        boundary.insert(boundary.index(v), fresh)
        faces.append([v, u, fresh])
        if fresh - 3 < len(turns):
            active = (u, fresh) if turns[fresh - 3] == 'L' else (fresh, v)
    q = len(boundary)
    core_adj = {v: set() for v in boundary}
    for f in faces:
        for u, v in zip(f, f[1:] + f[:1]):
            core_adj[u].add(v)
            core_adj[v].add(u)
    ends = [v for v in boundary if len(core_adj[v]) == 2]
    assert len(ends) == 2
    prescribed = ({v: q + 2 if v == 1 else 5 for v in boundary} if fan else
                  {v: 5 if v in ends else 6 for v in boundary})
    lengths = [prescribed[v] - len(core_adj[v]) for v in boundary]
    assert min(lengths) >= 1, (turns, lengths)
    parent = list(range(q))

    def find(i):
        if parent[i] != i:
            parent[i] = find(parent[i])
        return parent[i]

    for i, length in enumerate(lengths):
        if length == 1:
            parent[find(i)] = find((i - 1) % q)
    names = {find(i): q + k for k, i in enumerate(dict.fromkeys(find(j) for j in range(q)))}
    outer = [names[find(i)] for i in range(q)]
    fresh = q + len(names)
    ring = []
    for i, v in enumerate(boundary):
        path = [outer[(i - 1) % q]]
        for _ in range(max(0, lengths[i] - 2)):
            path.append(fresh)
            fresh += 1
        path.append(outer[i])
        if lengths[i] == 1:
            assert path[0] == path[1]
        else:
            ring.extend(path[:-1])
            faces.extend([[v, a, b] for a, b in zip(path, path[1:])])
        w = boundary[(i + 1) % q]
        faces.append([w, v, outer[i]])
    assert len(set(ring)) == len(ring)
    assert len(ring) == len(turns) + (7 if fan else 8)
    faces.append(ring[::-1])
    # Relabel ring first, retaining its complete cyclic order.
    names = {v: i for i, v in enumerate(ring + list(range(q)))}
    faces = [[names[v] for v in f] for f in faces]
    n = len(names)
    adjacency = {v: set() for v in range(n)}
    next_at = {}
    darts = Counter()
    for f in faces:
        assert len(set(f)) == len(f)
        for a, v, b in zip(f[-1:] + f[:-1], f, f[1:] + f[:1]):
            adjacency[v].add(a)
            adjacency[v].add(b)
            assert (v, b) not in next_at
            next_at[v, b] = a
            darts[v, b] += 1
    assert all(count == 1 and (v, u) in darts for (u, v), count in darts.items())
    assert n - len(darts) // 2 + len(faces) == 2
    stars = {}
    for v in range(n):
        ns = []
        w = min(adjacency[v])
        while w not in ns:
            ns.append(w)
            w = next_at[v, w]
        assert w == ns[0] and set(ns) == adjacency[v]
        stars[v] = ns
    for v in range(q):
        assert len(adjacency[names[v]]) == prescribed[v]
    return dict(turns=turns, ring=list(range(len(ring))), core=list(range(len(ring), n)),
                adjacency=adjacency, stars=stars, faces=faces)


def map_iso(source, target):
    """A literal plane map isomorphism, not just a degree-shape match."""
    if len(source['ring']) != target['ring'] or len(source['adjacency']) != target['vertices']:
        return None
    a = source['adjacency']
    target_stars = {v: [] for v in range(1, target['vertices'] + 1)}
    for u, v in target['darts']:
        target_stars[u].append(v)
    for orientation in (1, -1):
        for offset in range(len(source['ring'])):
            image = {v: 1 + ((offset + orientation * k) % target['ring'])
                     for k, v in enumerate(source['ring'])}
            queue = deque((v, w) for v in source['ring']
                          for w in a[v] if w in image)
            failed = False
            while queue and not failed:
                u, v = queue.popleft()
                if (len(a[u]) != len(target_stars[image[u]]) or
                        image[v] not in target_stars[image[u]]):
                    failed = True
                    break
                ns = source['stars'][u]
                ts = target_stars[image[u]]
                i, j = ns.index(v), ts.index(image[v])
                for k in range(len(ns)):
                    w = ns[(i + k) % len(ns)]
                    z = ts[(j + orientation * k) % len(ts)]
                    if w in image:
                        if image[w] != z:
                            failed = True
                            break
                    elif z in image.values():
                        failed = True
                        break
                    else:
                        image[w] = z
                        queue.append((w, u))
            if failed or len(image) != len(a):
                continue
            if all({image[w] for w in ns} == set(target_stars[image[v]])
                   for v, ns in a.items()):
                return dict(orientation=orientation, offset=offset,
                            vertex_map=[image[v] for v in range(len(a))])
    return None


def proper(adjacency, colours):
    return len(colours) == len(adjacency) and all(
        colours[v] in range(4) and colours[v] != colours[w]
        for v, ns in adjacency.items() for w in ns)


def edges(g):
    return [(v, w) for v, ns in g['adjacency'].items() for w in sorted(ns) if v < w]


def verify_rotations(g):
    seen = {0}
    todo = [0]
    while todo:
        for v in g['adjacency'][todo.pop()]:
            if v not in seen:
                seen.add(v)
                todo.append(v)
    assert seen == set(g['adjacency'])
    occurrence = Counter((u, v) for f in g['faces']
                         for u, v in zip(f, f[1:] + f[:1]))
    assert set(occurrence) == {(u,v) for u,ns in g['adjacency'].items() for v in ns}
    assert set(occurrence.values()) == {1}
    assert g['faces'][-1] == g['ring'][::-1]
    assert len(g['adjacency']) - len(occurrence)//2 + len(g['faces']) == 2
    for v, ns in g['stars'].items():
        assert set(ns) == g['adjacency'][v]
    return True


def from_faces(faces, ring):
    adjacency = {v:set() for f in faces for v in f}
    successor = {}
    for face in faces:
        for previous,v,following in zip(face[-1:]+face[:-1],face,face[1:]+face[:1]):
            adjacency[v].update((previous,following))
            assert (v,following) not in successor
            successor[v,following] = previous
    stars = {}
    for v,ns in adjacency.items():
        w = min(ns)
        star = []
        while w not in star:
            star.append(w)
            w = successor[v,w]
        assert w == star[0] and set(star) == ns
        stars[v] = star
    result = dict(adjacency=adjacency,stars=stars,faces=faces,ring=ring)
    verify_rotations(result)
    return result


def actual_end_extension(g):
    """Subdivide the end triangle, then move its old boundary vertex inside."""
    r, n = len(g['ring']), len(g['adjacency'])
    assert g['ring'] == list(range(r))
    a,b = 0,1
    faces = []
    c = None
    for face in g['faces'][:-1]:
        if a in face and face[(face.index(a)+1)%3] == b:
            assert c is None
            c = face[(face.index(a)+2)%3]
            faces.extend([[a,n,c],[n,b,c]])
        else:
            faces.append(face)
    assert c == r and len(g['adjacency'][c]) == 5
    ring = [0,n]+list(range(1,r))
    middle = from_faces(faces+[ring[::-1]],ring)
    assert b not in middle['adjacency'][a]
    # These are the three consecutive positions r-1,0,n on the new rim.
    fan = [r-1,0,n]
    ring[0] = n+1
    target = from_faces(faces+[[0,r-1,n+1],[n,0,n+1],ring[::-1]],ring)
    assert len(target['adjacency'][0]) == 5
    assert len(target['adjacency'][c]) == 6
    return target, dict(triangle=[a,b,c,n],fan=fan+[n+1])


def end_extension_witnesses(g, target, operation):
    """Check both branches jointly; no list of complete colourings is saved."""
    a,b,c,new = operation['triangle']
    u,m,v,fresh = operation['fan']
    vertices, values = colorings(target['adjacency'])
    counts = Counter(ordinary=0,equal_endpoint=0)
    for values_at in values:
        colours = dict(zip(vertices,values_at))
        assert colours[fresh] not in {colours[u],colours[m],colours[v]}
        assert colours[new] not in {colours[a],colours[b],colours[c]}
        if colours[a] != colours[b]:
            assert proper(g['adjacency'],[colours[i] for i in range(len(g['adjacency']))])
            assert colours[new] == colours[a]^colours[b]^colours[c]
            counts['ordinary'] += 1
        else:
            # Exactly the old edge a--b is allowed to have equal colours.
            assert all((colours[x] == colours[y]) == ({x,y} == {a,b})
                       for x,ns in g['adjacency'].items() for y in ns)
            counts['equal_endpoint'] += 1
    assert counts['ordinary'] and counts['equal_endpoint']
    parent_vertices,parent_values=colorings(g['adjacency'])
    quotient,image=contracted(g['adjacency'],a,b)
    quotient_vertices,quotient_values=colorings(quotient)
    produced=[set(),set()]
    for branch,(old_vertices,old_values) in enumerate([
            (parent_vertices,parent_values),(quotient_vertices,quotient_values)]):
        for old_values_at in old_values:
            parent_colours=dict(zip(old_vertices,old_values_at))
            old={x:parent_colours[image(x) if branch else x] for x in g['adjacency']}
            for f in range(4):
                if f in {old[a],old[b],old[c]}:
                    continue
                expanded=old|{new:f}
                for z in range(4):
                    if z not in {expanded[u],expanded[m],expanded[v]}:
                        full=expanded|{fresh:z}
                        assert proper(target['adjacency'],[full[i] for i in vertices])
                        produced[branch].add(tuple(full[i] for i in vertices))
    assert produced[0].isdisjoint(produced[1])
    assert produced[0]|produced[1] == values
    assert [len(xs) for xs in produced] == [counts['ordinary'],counts['equal_endpoint']]
    return dict(target_colourings_with_vertex_zero_fixed=len(values),**counts,
                parent_colourings=len(parent_values),
                quotient_colourings=len(quotient_values),
                all_branches_reconstructed=True,
                old_cap_colour_retained=True,
                repair_transport_proved=False)


def constructive_counterexample():
    parent, target = geometry('L'), geometry('LR')
    verify_rotations(parent)
    verify_rotations(target)
    source_colours = [0,1,0,1,0,2,1,2,3,3,2,1,0,3]
    assert proper(parent['adjacency'], source_colours)
    adjacency = {v:set(ns) for v,ns in parent['adjacency'].items()}
    ring = parent['ring'].copy()
    faces = deepcopy(parent['faces'][:-1])
    ear = 14
    adjacency[ear] = {4,5}
    adjacency[4].add(ear)
    adjacency[5].add(ear)
    ring.insert(5,ear)
    faces.append([5,4,ear])
    fresh = 15
    fan = [ear,5,6]
    adjacency[fresh] = set(fan)
    for v in fan:
        adjacency[v].add(fresh)
    ring[6] = fresh
    faces.extend([[5,ear,fresh],[6,5,fresh],ring[::-1]])
    occurrence = Counter((u,v) for f in faces for u,v in zip(f,f[1:]+f[:1]))
    assert set(occurrence.values()) == {1}
    assert set(occurrence) == {(u,v) for u,ns in adjacency.items() for v in ns}
    assert len(adjacency) - len(occurrence)//2 + len(faces) == 2
    colours = source_colours + [3,0]
    assert proper(adjacency,colours)
    rim = [colours[v] for v in ring]
    assert rim == [0,1,0,1,0,3,0,1,2,3]
    trace = [rim[i] ^ rim[(i+1)%len(rim)] for i in range(len(rim))]
    assert trace == [1,1,1,1,3,3,1,3,1,3]
    lists = {v:sorted(set(range(4)) - {rim[u] for u in target['adjacency'][v] if u < 10})
             for v in target['core']}
    assert lists[14] == lists[15] == [2]
    assert 15 in target['adjacency'][14]
    # The obstruction is pointwise. One actual exterior-component switch
    # changes the offending boundary and a complete target colouring exists.
    active = {i for i,c in enumerate(rim) if c in (1,2)}
    component, todo = {3}, [3]
    while todo:
        i = todo.pop()
        for j in ((i-1)%10,(i+1)%10):
            if j in active and j not in component:
                component.add(j)
                todo.append(j)
    assert component == {3}
    after = [3-c if i in component else c for i,c in enumerate(rim)]
    restored = after + [2,3,1,0,1,2]
    assert proper(target['adjacency'],restored)
    # These two controls ensure that the edge and literal source witness
    # actually participate in the failure.
    corrupted = colours.copy()
    corrupted[15] = 3
    assert not proper(adjacency,corrupted)
    without_edge = {v:set(ns) for v,ns in target['adjacency'].items()}
    without_edge[14].remove(15)
    without_edge[15].remove(14)
    relaxed = rim + [2,3,1,0,2,2]
    assert proper(without_edge,relaxed) and not proper(target['adjacency'],relaxed)
    # Tie the finite program to the exact Lean objects.
    lean = (ROOT/LEAN).read_text()
    for name,g,n in [('parent',parent,14),('target',target,16)]:
        literal = re.search(r'def '+name+r'.*?:= fromEdges '+str(n)+r' (\[[^\n]+\])',lean).group(1)
        actual = [tuple(map(int,p)) for p in re.findall(r'\((\d+),(\d+)\)',literal)]
        assert actual == edges(g)
    parent_text=re.search(r'def parentValues.*?\!\[([^]]+)\]',lean,re.S).group(1)
    assert [int(c) for c in re.findall(r'c([0-3])',parent_text)] == source_colours
    word_text=re.search(r'def word : List Color := \[([^]]+)\]',lean).group(1)
    assert [int(c) for c in re.findall(r'c([0-3])',word_text)] == trace
    repaired_text=re.search(r'def repairedColour.*?\!\[([^]]+)\]',lean,re.S).group(1)
    assert [int(c) for c in re.findall(r'c([0-3])',repaired_text)] == restored
    assert 'BoundaryEarRepair.ear parent 4 5' in lean
    assert 'BoundaryFanRepair.grow earGraph none (some 5) (some 6)' in lean
    return dict(parent_vertices=14,constructed_vertices=16,target_vertices=16,
                ear=[4,5],fan=fan,source_colouring=source_colours,
                constructed_colouring=colours,constructed_ports=ring,
                target_boundary=rim,trace=trace,
                adjacent_forced_vertices=[14,15],forced_colour=2,
                outside_cycle_component=sorted(component),
                repaired_target_colouring=restored,
                corrupted_source_rejected=True,edge_deletion_control_extends=True,
                scope='The stated pointwise split/fan reconstruction fails; one actual exterior switch repairs this example. No trapped class or reducibility failure is claimed.')


def existing_three_pentagon_limit():
    """Verify the saved obstruction, without rerunning closure discovery."""
    certificate = ROOT/'tools/fourcolor/classical/diamond-contract-family-probe.json'
    saved = json.loads(certificate.read_text())
    source = ROOT/'lean/fourcolor-classical/MettapediaFourColor/DiamondConfigurations.lean'
    assert sha256(source.read_bytes()).hexdigest() == saved['source_sha256'][str(source.relative_to(ROOT))]
    adjacency, ring, _ = diamond_geometry(source.read_text(),2,0)
    assert sorted(len(ns) for v,ns in adjacency.items() if v not in ring) == [5,5,5,7]
    keys, values = colorings(adjacency)
    good = support(keys,values,ring)
    bad = {tuple(map(int,w)) for w in saved['closed_words'].split()}
    witnesses = dict(zip((tuple(map(int,w)) for w in saved['closed_words'].split()),
                         saved['closed_chromograms'].split()))
    universe = frozenset(w for w in product((1,2,3),repeat=8) if reduce(xor,w,0)==0)
    check_closed(universe,bad,witnesses,good)
    assert len(bad)==882
    return dict(prescribed_degrees=[7,5,5,5],ordered_ports=8,
                existing_abstract_closed_words=len(bad),
                certificate_sha256=sha256(certificate.read_bytes()).hexdigest(),
                physical_exterior_realization_claimed=False,
                every_possible_reduction_refuted=False,
                scope='The existing three-pentagon diamond repair domain does not extend to degree seven by its unconditional abstract Kempe contract. A degree-seven hub with four pentagons is a different family.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--configurations',type=Path,required=True)
    parser.add_argument('--output',type=Path)
    parser.add_argument('--check',type=Path)
    args = parser.parse_args()
    started = time.monotonic()
    raw = args.configurations.read_bytes()
    assert sha256(raw).hexdigest() == EXPECTED_HASHES['configurations']
    sources = records(raw.decode())
    reference = ROOT/'lean/externals/fourcolor/FourColor/Configurations.lean'
    assert sha256(reference.read_bytes()).hexdigest() == EXPECTED_HASHES['lean_programs']
    geometry_source = ROOT/'lean/externals/fourcolor/FourColor/CfMap.lean'
    assert sha256(geometry_source.read_bytes()).hexdigest() == EXPECTED_HASHES['lean_geometry']
    programs = inventory.read_lean_programs(reference.read_text())
    strips = []
    for q,i in [(4,4),(5,7),(6,13),(7,17)]:
        g = geometry(('LR'*q)[:q-4])
        verify_rotations(g)
        r = len(g['ring'])
        path = [r,r+2,r+1]+list(range(r+3,r+q))
        assert all((path[b] in g['adjacency'][path[a]]) == (abs(a-b) in (1,2))
                   for a in range(q) for b in range(q))
        assert [len(g['adjacency'][v]) for v in path] == [5]+[6]*(q-2)+[5]
        iso = map_iso(g,sources[i-1])
        assert iso is not None
        decoded = decode(programs[i-1][2])
        bridge = isomorphism(sources[i-1],decoded)
        assert bridge is not None
        verify_rows(sources[i-1],decoded,bridge)
        wrong = deepcopy(g)
        wrong['ring'][0],wrong['ring'][1] = wrong['ring'][1],wrong['ring'][0]
        assert map_iso(wrong,sources[i-1]) is None
        strips.append(dict(configuration=i,core_vertices=q,ring=q+4,
                           core_path_order=path,
                           degrees_along_path=[5]+[6]*(q-2)+[5],
                           complete_rotation_bridge=iso,
                           reference_orientation=bridge['orientation'],
                           wrong_boundary_order_rejected=True,
                           existing_original_certificate_replaced=i==4))
    extensions=[]
    for q,i in [(4,7),(5,13),(6,17)]:
        g=geometry(('LR'*q)[:q-4])
        enlarged,operation=actual_end_extension(g)
        iso=map_iso(enlarged,sources[i-1])
        assert iso is not None
        extensions.append(dict(parent_core_vertices=q,target_configuration=i,
                               operation=operation,complete_rotation_bridge=iso,
                               joint_witnesses=end_extension_witnesses(g,enlarged,operation)))
    fans=[]
    for n,i in [(6,2),(7,24)]:
        g=geometry('L'*(n-6),fan=True)
        verify_rotations(g)
        iso=map_iso(g,sources[i-1])
        assert iso is not None
        fans.append(dict(configuration=i,hub=n,consecutive_pentagons=n-3,
                         ring=n+1,complete_rotation_bridge=iso,
                         uniform_unbounded_repair_proved=False))
    remaining=[]
    for i in [1,6,25]:
        s=sources[i-1]
        core=set(range(s['ring']+1,s['vertices']+1))
        adjacency={v:[w for a,w in s['darts'] if a==v] for v in core}
        remaining.append(dict(configuration=i,ring=s['ring'],
                              core_vertices=len(core),
                              prescribed_degrees=sorted(map(len,adjacency.values())),
                              internal_neighbour_counts=sorted(sum(w in core for w in ns) for ns in adjacency.values()),
                              existing_original_certificate_replaced=i==1))
    counterexample=constructive_counterexample()
    report=dict(schema=1,evidence='INDEPENDENT_FINITE_PROGRAM_AND_SEPARATE_LEAN_OBSTRUCTION',
                source_hashes={'configurations':sha256(raw).hexdigest(),
                               'lean_programs':sha256(reference.read_bytes()).hexdigest(),
                               'lean_geometry':sha256(geometry_source.read_bytes()).hexdigest(),
                               'obstruction':sha256((ROOT/LEAN).read_bytes()).hexdigest(),
                               'verifier':sha256(Path(__file__).read_bytes()).hexdigest()},
                verifier_dependencies={name:sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
                                       for name in ['configuration_map_isomorphism.py',
                                                    'diamond_coloring_alternatives.py',
                                                    'probe_diamond_contract_family.py',
                                                    'probe_diamond_joint_repair.py',
                                                    'probe_diamond_kempe.py']},
                strip_definition='The square of a q-vertex path, q>=4; two degree-five ends and all other prescribed degrees six; complete ring size q+4.',
                literal_strips=strips,fans=fans,other_head_shapes=remaining,
                actual_end_extensions=extensions,
                three_pentagon_domain_limit=existing_three_pentagon_limit(),
                original_repair_roots_already_replaced=[1,2,3,4],
                new_original_repair_roots_replaced=[],
                counterexample=counterexample,
                uniform_strip_repair_proved=False,
                universal_geometric_supply_proved=False,
                classical_baseline={'configurations':633,'original_certificates':629,'rules':32})
    if args.check:
        assert report==json.loads(args.check.read_text()),'Replay differs from saved receipt'
    if args.output:
        assert args.output.resolve()!=args.configurations.resolve()
        args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(strips=len(strips),fans=len(fans),
                          exact_transport_refuted=True,example_repaired=True,
                          seconds=round(time.monotonic()-started,3))))


if __name__=='__main__':
    main()
