"""Replay the physical consumer and small scalar plan of the P2 selector.

The arbitrary-exterior theorem is proved in Lean. This replay identifies
its native tangle with the existing common exterior and checks the one
current crossing and complete shared colouring. It adds no graph input,
colouring-class search or new exterior field table.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re

from check_p2_defect_relocation import replay as relocation, vector, integers
from check_l0_facial_history_obstruction import components

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
LEAN = ROOT / 'lean/mettapedia/Mettapedia/GraphTheory/FourColor'
RECEIPT = HERE / 'p2-cross-hole-exchange-measurements.json'


def replay():
    old = relocation()
    assert old['source_rank'] == 8 and old['target_rank'] == 6
    proof = (LEAN / 'P2DefectRelocation.lean').read_text()
    native = (LEAN / 'P2CrossHoleNative.lean').read_text()
    source = (LEAN / 'L0SourceParityReturnObstruction.lean').read_text()
    incidence = [set(integers(x)) for x in re.findall(r'\{([^}]*)\}', vector(source, 'inc'))]
    cut = set(old['geometric_site_vertices'])
    incidence = [s-cut for s in incidence]
    common = integers(vector(proof, 'commonOldEdge'))
    ports = list(range(78, 84)) + integers(vector(proof, 'newPort'))
    internal = [e for e in common if e not in ports]
    outside = sorted(set.union(*(incidence[e] for e in common)))
    assert len(outside) == 46 and len(internal) == 63 and len(set(ports)) == 12
    assert integers(vector(native, 'originalVertex')) == outside
    assert integers(vector(native, 'internalEdge')) == internal
    assert integers(vector(native, 'portEdge')) == ports
    index = {v:i for i,v in enumerate(outside)}
    starts = [index[min(incidence[e])] for e in internal]
    ends = [index[max(incidence[e])] for e in internal]
    pv = [index[next(iter(incidence[e]))] for e in ports]
    assert integers(vector(native, 'start')) == starts
    assert integers(vector(native, 'finish')) == ends
    assert integers(vector(native, 'portVertex')) == pv

    current = [c+1 for c in integers(vector(source, 'a1'))]
    for k, pair in enumerate(((1,2), (2,3))):
        route = integers(re.search(r'\bdef route'+str(k)+r'[^\n]*:=\s*\[([^]]*)\]', proof)[1])
        part, = [p for p in components(current, incidence, pair) if ports[2*k] in p]
        assert set(route) == set(part)
        current = [sum(pair)-c if e in part else c for e,c in enumerate(current)]
    assert tuple(current[e] for e in ports) == (2,3,2,2,1,2,3,2,1,2,3,3)
    assert all({current[e] for e in common if v in incidence[e]} == {1,2,3}
               for v in outside)

    walk_text = vector(native, 'crossingWalk')
    walk = []
    for inside, bit, boundary in re.findall(r'\.inl \((\d+),(true|false)\)|\.inr (\d+)', walk_text):
        if boundary:
            p = int(boundary)
            walk.append((ports[p], pv[p], None))
        else:
            i, b = int(inside), bit == 'true'
            walk.append((internal[i], ends[i] if b else starts[i], b))
    assert len(walk) == 24 and walk[0][0] == ports[1] and walk[-1][0] == ports[6]
    for e,v,b in walk:
        assert current[e] in (1,3) and outside[v] in incidence[e]
    for (e,v,b),(f,w,c) in zip(walk,walk[1:]):
        assert v == w or e == f and b is not None and c is not None and b != c

    rp = components(current, incidence, (1,3))
    partners = {}
    for root in (1,4):
        part, = [p for p in rp if ports[root] in p]
        contacts = [p for p,e in enumerate(ports) if e in part]
        assert len(contacts) == 2
        partners[root], = set(contacts)-{root}
    assert partners == {1:6, 4:8}
    selected = 4 if partners[1] == 11 else 1
    assert selected == 1
    actual, = [p for p in rp if ports[selected] in p]
    route = integers(re.search(r'\bdef route2[^\n]*:=\s*\[([^]]*)\]', proof)[1])
    assert set(actual) == set(route)
    final = [4-c if e in actual else c for e,c in enumerate(current)]
    assert tuple(final[e] for e in ports[:6]) == old['old_final_word']
    assert tuple(final[e] for e in ports[6:]) == old['new_final_word']
    assert all({final[e] for e in common if v in incidence[e]} == {1,2,3}
               for v in outside)

    # Only two endpoint values are varied, not independent pair matchings
    # or abstract transitions between whole colouring states.
    scalar_partner_cases = 0
    for a in (6,8,10,11):
        for b in (6,8,10,11):
            if a == b:
                continue
            selected_partner = b if a == 11 else a
            assert selected_partner in (6,8,10)
            scalar_partner_cases += 1
    files = [Path(__file__), HERE/'check_p2_defect_relocation.py',
             HERE/'p2-defect-relocation-measurements.json']
    files += [LEAN/(n+'.lean') for n in (
        'P2CrossHoleExchange', 'P2CrossHoleNative', 'P2CrossHoleExchangeAudit')]
    return dict(
        classification='Kernel-checked uniform selector with an exact physical native consumer',
        exterior_domain='arbitrary finite cubic twelve-port tangles with the specified current word',
        independently_chosen_matchings=False,
        current_matching_supplied_by_actual_components=True,
        selected_region_is_one_maximal_current_component=True,
        explicit_residual='red/purple mate of old contact1 is old contact4',
        old_rim_witness_and_new_site_share_one_complete_field=True,
        canonical_port_readings=2, ready_branch=True,
        alternate_reading_geometrically_admitted_in_general=False,
        scalar_ordered_partner_cases=scalar_partner_cases,
        scalar_cap_cases=6,
        native_vertices=46, native_interior_edges=63, native_ports=12,
        native_current_word=[current[e] for e in ports],
        native_actual_old_to_new_mates=partners,
        native_selected_old_contact=selected,
        native_source_and_target_field_match_previous_relocation=True,
        geometric_site_and_route_supply=False,
        uniform_strict_descent=False,
        source_retained62_absence=False,
        P2_proved=False, P2_refuted=False,
        new_graph_inputs=0, new_literal_exterior_field_tables=0,
        colouring_class_or_history_search=False,
        unconditional_original_certificate_dependencies_removed=0,
        source_sha256={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()
                       for p in files})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    result = json.loads(json.dumps(replay()))
    if args.check:
        assert result == json.loads(RECEIPT.read_text()), 'Cross-hole receipt differs.'
    else:
        RECEIPT.write_text(json.dumps(result, indent=2)+'\n')
    print('P2 cross-hole selector: PASS; exact native shared field and one actual component; universal supply and descent remain open.')


if __name__ == '__main__':
    main()
