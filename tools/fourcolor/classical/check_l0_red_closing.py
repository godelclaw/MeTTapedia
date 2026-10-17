"""Replay the red closing-edge law and its preserved blue control.

The graph and both colourings are reused from earlier physical examples.
The test reads the actual rotation trace, recomputes current maximal
components, and fills the literal larger rim. It does not search for new
colourings or claim universal native classwise supply.
"""
from pathlib import Path
import argparse
import hashlib
import json

import networkx as nx
from alternating_lobe_probe import small_cyclic_cuts
from check_branched_constructor_repair import expanded_layout, insert, ordered_ports
from check_l0_hexagon_supplier_obstruction import edge, faces, native
from check_l0_pentagon_trap_extraction import components, proper, stars_of, switched
from check_l0_two_phase_selection import ready

HERE = Path(__file__).resolve().parent
INPUT = HERE/'l0-red-closing-input.json'
RECEIPT = HERE/'l0-red-closing-replay.json'


def replay():
    given = json.loads(INPUT.read_text())
    source = HERE/given['source_fixture']
    assert hashlib.sha256(source.read_bytes()).hexdigest() == given['source_sha256']
    raw = json.loads(source.read_text())
    old = {int(v): list(ws) for v,ws in raw['smaller_rotation'].items()}
    path = given['path']; ports = ordered_ports(old,path)
    target,_ = insert(old,path,ports,expanded_layout(path,ports))
    endpoints = [native(old),native(target)]
    graph = nx.Graph((v,w) for v,ws in old.items() for w in ws)
    cuts = small_cyclic_cuts(nx.convert_node_labels_to_integers(graph))
    assert not cuts['cyclic_cuts_of_size_at_most_four']
    kept = set(old)-set(path)
    exterior = sorted({edge(v,w) for v in kept for w in old[v] if w in kept})
    exterior += [edge(*p) for p in ports]
    incidence = [set(e)&kept for e in exterior]; stars = stars_of(incidence)
    rotation = lambda d: (d[0],old[d[0]][(old[d[0]].index(d[1])+1)%3])
    reverse = lambda d: d[::-1]
    following = lambda d: reverse(rotation(d))
    root = tuple(given['root'])
    a = reverse(rotation(root)); b = following(a); c = following(b)
    f = reverse(rotation(reverse(root))); g = following(f); h = following(g)
    x = rotation(rotation(reverse(rotation(rotation(a)))))
    y = reverse(rotation(rotation(x))); z = reverse(rotation(rotation(y)))
    bases = [rotation(rotation(root)),a,b,c,rotation(rotation(reverse(root))),f,g,h,
             x,y,z,reverse(rotation(rotation(b))),reverse(rotation(y))]
    vertices = [d[0] for d in bases]
    assert len(set(vertices)) == 13
    assert [vertices[i] for i in (1,8,9,10)] == path

    def dart(v,s):
        d = bases[v]
        for _ in range(s):
            d = rotation(d)
        return d

    walks = faces(old); which = {d:i for i,f in enumerate(walks) for d in f}
    marked = {which[root],which[rotation(root)]}
    assert len(marked)==2 and all(len(walks[i])==5 for i in marked)
    assert len(walks[which[dart(2,0)]])==6
    assert reverse(dart(11,2)) == dart(12,1)
    perimeter_slots = [(0,2),(1,1),(2,1),(4,0),(4,2),(5,1),(6,1),(0,0)]
    perimeter = {edge(*dart(v,s)) for v,s in perimeter_slots}
    cap = set(vertices[:8])
    assert all(w not in cap for i in (1,2,3,5,6,7) for _,w in [dart(i,2)])
    records = []
    for record in given['fields']:
        initial = tuple(record['initial_field'])
        assert len(initial)==len(exterior) and initial[-6:]==(2,3,3,2,1,1)
        assert proper(initial,stars)
        values = dict(zip(exterior,initial))
        for i,colour in enumerate((3,2,1)):
            values[edge(path[i],path[i+1])] = colour
        assert all({values[edge(v,w)] for w in ws}=={1,2,3} for v,ws in old.items())
        assert [values[edge(*dart(v,s))] for v,s in perimeter_slots]==[1,2,1,2,1,2,1,2]
        boundary = {e for e in values if (which[e] in marked)!=(which[e[::-1]] in marked)}
        assert boundary == perimeter
        first = next(part for part in components(initial,(1,2),incidence,stars) if len(exterior)-6 in part)
        assert {exterior[e] for e in first}==perimeter and len(first)==8
        current = switched(initial,(1,2),first)
        assert proper(current,stars) and current[-6:]==(1,3,3,2,1,2)
        second = next(part for part in components(current,(1,3),incidence,stars) if len(exterior)-6 in part)
        final = switched(current,(1,3),second)
        assert proper(final,stars)
        closing_colour = values[edge(*dart(11,2))]
        if record['closing_colour']=='red':
            assert closing_colour==1 and len(second)==4
            assert {exterior[e] for e in second} == {
                edge(*dart(2,0)),edge(*dart(2,2)),edge(*dart(11,2)),edge(*dart(12,0))}
            assert final[-6:]==(3,1,3,2,1,2) and ready(final[-6:])
            owners = [target[v][old[v].index(u)] for u,v in ports]
            cycle = [owners[0],None,owners[1],owners[2],owners[3],None,owners[4],owners[5]]
            extra = set(target)-kept-set(owners)
            cycle[1] = next(v for v in extra if cycle[0] in target[v] and cycle[2] in target[v])
            cycle[5] = next(v for v in extra if v!=cycle[1])
            full = dict(zip(exterior[:-6],final[:-6]))
            full.update((edge(owners[i],ports[i][1]),final[-6+i]) for i in range(6))
            rim = [2,3,2,1,3,2,3,1,1]
            full.update((edge(cycle[i],cycle[(i+1)%8]),rim[i]) for i in range(8))
            full[edge(cycle[1],cycle[5])] = rim[8]
            assert set(full)=={edge(v,w) for v,ws in target.items() for w in ws}
            assert all({full[edge(v,w)] for w in ws}=={1,2,3} for v,ws in target.items())
            assert all(full[e]==final[i] for i,e in enumerate(exterior[:-6]))
        else:
            assert record['closing_colour']=='blue' and closing_colour==2
            assert len(second)==13 and not ready(final[-6:])
        records.append({'closing_colour':record['closing_colour'],'first_edges':len(first),
                        'second_edges':len(second),'final_word':final[-6:],'ready':ready(final[-6:]),
                        'literal_rim_reconstructed':record['closing_colour']=='red'})
    return {'native_endpoints':endpoints,'source_cyclic_five_cut_check':cuts,
            'source_path':path,'trace_root':root,'trace_vertices':vertices,
            'marked_faces':sorted(marked),'closing_face_length':6,
            'cap_six_passive_slots_exposed':True,'records':records,
            'new_graph_inputs':0,'new_colouring_models':0,
            'geometry_kernel_fixture':False,'universal_L0_proved_or_refuted':False,
            'input_sha256':hashlib.sha256(INPUT.read_bytes()).hexdigest(),
            'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check',action='store_true')
    args = parser.parse_args()
    result = replay()
    encoded = json.dumps(result,indent=2,sort_keys=True)+'\n'
    if args.check:
        assert RECEIPT.read_text()==encoded, 'stale red closing-edge receipt'
    else:
        RECEIPT.write_text(encoded)
    print('Red closing-edge replay passed: one reused native source, exact face trace, '
          '8+4 current-component repair and literal rim; preserved blue control does not finish.')


if __name__=='__main__':
    main()
