"""Replay both actual retained-path suppliers on the saved native source.

The complete source field is unchanged; reversing the path gives the other
possible endpoint of the marked component. Check literal incidence, proper
gluing, component restriction and the pentagon-to-rim reconstruction. This
does not assert that a permanently trapped class exists or is excluded.
"""
from pathlib import Path
import argparse
import hashlib
import json

import check_l0_hexagon_supplier_obstruction as source_check
from check_l0_two_phase_selection import rim_colours

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
PROOF = REPO/'lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0PentagonTrapExtraction.lean'
RECEIPT = HERE/'l0-pentagon-trap-measurements.json'
PAIRS = ((1, 2), (1, 3), (2, 3))


def stars_of(incidence):
    vertices = set().union(*incidence)
    return {v: {e for e, vs in enumerate(incidence) if v in vs} for v in vertices}


def proper(field, stars):
    return all({field[e] for e in star} == {1, 2, 3} and len(star) == 3
               for star in stars.values())


def components(field, pair, incidence, stars):
    unused = {e for e, c in enumerate(field) if c in pair}
    result = []
    while unused:
        region = {min(unused)}
        queue = list(region)
        for e in queue:
            for v in incidence[e]:
                for f in stars[v]-region:
                    if field[f] in pair:
                        region.add(f)
                        queue.append(f)
        unused -= region
        result.append(frozenset(region))
    return result


def switched(field, pair, region):
    return tuple(sum(pair)-c if e in region else c for e, c in enumerate(field))


def replay():
    geometry = source_check.replay()['native_endpoints']
    given_path = HERE/'l0-hexagon-supplier-input.json'
    given = json.loads(given_path.read_text())
    source = HERE/given['source_fixture']
    raw = json.loads(source.read_text())
    rotation = {int(v): tuple(ws) for v, ws in raw['smaller_rotation'].items()}
    original_path = tuple(given['path'])
    original_ports = list(map(tuple, given['ports']))
    kept = set(rotation)-set(original_path)
    edges = sorted({source_check.edge(v, w) for v in kept for w in rotation[v] if w in kept})
    initial = tuple(given['initial_field'])
    terminal = initial
    for command in given['actual_repair']:
        terminal = switched(terminal, tuple(command['pair']), set(command['component_edge_indices']))

    results = []
    for reverse in (False, True):
        path = original_path[::-1] if reverse else original_path
        ports = source_check.construction.ordered_ports(rotation, path)
        order = [original_ports.index(p) for p in ports]
        field = initial[:51]+tuple(initial[51+p] for p in order)
        incidence = [set(e) & kept for e in edges]+[{p[1]} for p in ports]
        stars = stars_of(incidence)
        assert len(edges) == 51 and len(field) == len(incidence) == 57
        assert proper(field, stars)
        a, b, c = field[-6:-3]
        assert {a, b, c} == {1, 2, 3} and field[-6:] == (a, b, c, b, a, c)
        pair = tuple(sorted((b, c)))
        marked = next(r for r in components(field, pair, incidence, stars) if 54 in r)
        ends = sorted(e-51 for e in marked if e >= 51)
        assert ends == ([3, 5] if reverse else [2, 3])
        after = switched(field, pair, marked)
        assert proper(after, stars)

        # Retain the actual three path vertices from the eight-vertex rim.
        # Append the two interior edges, right end, then left end.
        vertices = (-1, -2, -3)
        aux_inc = [set(vs) for vs in incidence]
        for p, v in zip((1, 2, 3), vertices):
            aux_inc[51+p].add(v)
        aux_inc += [{vertices[0], vertices[1]}, {vertices[1], vertices[2]},
                    {vertices[2]}, {vertices[0]}]
        aux_stars = stars_of(aux_inc)
        inside, end_colours = ((a, b), (a, c)) if reverse else ((c, a), (b, a))
        joined = after+inside+end_colours
        assert len(aux_stars) == 39 and len(joined) == len(aux_inc) == 61
        assert proper(joined, aux_stars) and joined[:57] == after
        outer = (51, 60, 59, 55, 56)
        assert {i for i, vs in enumerate(aux_inc) if len(vs) == 1} == set(outer)

        # Every current auxiliary switch restricts to whole original
        # components, including components not incident with any port.
        restrictions, closed = 0, 0
        for colours in PAIRS:
            old_components = components(after, colours, incidence, stars)
            for region in components(joined, colours, aux_inc, aux_stars):
                restricted = region & set(range(57))
                assert all(not(r & restricted) or r <= restricted for r in old_components)
                assert frozenset().union(*(r for r in old_components if r <= restricted)) == restricted
                changed = switched(joined, colours, region)
                assert proper(changed, aux_stars)
                assert changed[:57] == switched(after, colours, restricted)
                assert proper(changed[:57], stars)
                restrictions += 1
                closed += not bool(region & set(outer))

        # Independently interpret a known literal rim as pentagon plus
        # retained path, then reconstruct all nine rim edges exactly.
        # Reachability of this auxiliary field from joined is not assumed.
        final = terminal[:51]+tuple(terminal[51+p] for p in order)
        rim = rim_colours(final[-6:])
        assert rim is not None
        aux_final = final+(rim[2], rim[3], rim[4], rim[1])
        assert proper(aux_final, aux_stars)
        word5 = tuple(aux_final[i] for i in outer)
        cycle = (rim[0], rim[8], rim[5], rim[6], rim[7])
        assert all({word5[i], cycle[(i-1) % 5], cycle[i]} == {1, 2, 3}
                   for i in range(5))
        rebuilt = [cycle[0], aux_final[60], aux_final[57], aux_final[58],
                   aux_final[59], cycle[2], cycle[3], cycle[4], cycle[1]]
        assert rebuilt == rim
        results.append({'reversed_source_path': reverse, 'initial_word': list(field[-6:]),
                        'actual_marked_port_ends': ends,
                        'actual_marked_component_edges': sorted(marked),
                        'after_word': list(after[-6:]),
                        'auxiliary_vertices': len(aux_stars), 'auxiliary_edges': len(aux_inc),
                        'ordered_five_port_edge_indices': list(outer),
                        'current_component_restrictions_checked': restrictions,
                        'current_closed_components_checked': closed,
                        'complete_field_restriction_and_gluing': True,
                        'literal_pentagon_rim_reconstruction': True})
    paths = [Path(__file__).resolve(), given_path, source, PROOF,
             Path(source_check.__file__), HERE/'check_l0_two_phase_selection.py']
    return {'native_source_and_target': geometry, 'branches': results,
            'all_current_pairs_and_closed_components_included': True,
            'permanent_pentagon_trap_excluded': False,
            'universal_L0_proved': False, 'new_colouring_table_bytes': 0,
            'sha256': {str(p.relative_to(REPO)): hashlib.sha256(p.read_bytes()).hexdigest()
                       for p in paths}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = replay()
    if args.check:
        assert json.loads(RECEIPT.read_text())['program_result'] == result
        print('Pentagon-trap extraction replay passed: both actual mate branches, complete fields, component restriction and literal rim reconstruction.')
    else:
        print(json.dumps({'program_result': result}, indent=2))


if __name__ == '__main__':
    main()
