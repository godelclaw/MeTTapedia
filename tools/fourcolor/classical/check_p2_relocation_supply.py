"""Replay the failed parity-only choice rule for a P2 charge triangle.

One specified second component leaves no third-pair crossing. The actual
original-map separator has eleven edges. Another choice on this same
source succeeds; this is not a counterexample to existential relocation,
the minimum-constrained mechanism or weak P2.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re

import networkx as nx

from check_p2_defect_relocation import replay as good_relocation, vector, integers
from check_branched_constructor_repair import edge, class_check, expanded_layout, insert
from check_l0_facial_history_obstruction import components, rim

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
LEAN = ROOT / 'lean/mettapedia/Mettapedia/GraphTheory/FourColor'
RECEIPT = HERE / 'p2-relocation-supply-measurements.json'
INPUT = HERE / 'l0-source-parity-return-input.json'
PROOF = LEAN / 'P2DefectRelocation.lean'
SOURCE = LEAN / 'L0SourceParityReturnObstruction.lean'


def flux(word):
    value = 0
    for c in word:
        value ^= c
    return value


def replay():
    good = good_relocation()
    assert good['original_internal_six']['admitted']
    assert good['retained_index_3_present'] and not good['globally_minimum_P2_witness']
    proof, source = PROOF.read_text(), SOURCE.read_text()
    cut_core = set(good['geometric_site_vertices'])
    incidence = [set(integers(s))-cut_core
                 for s in re.findall(r'\{([^}]*)\}', vector(source, 'inc'))]
    common = integers(vector(proof, 'commonOldEdge'))
    ports = list(range(78, 84)) + integers(vector(proof, 'newPort'))
    current = [c+1 for c in integers(vector(source, 'a1'))]
    outside = set.union(*(incidence[e] for e in common))

    def proper(field):
        assert all({field[e] for e in common if v in incidence[e]} == {1,2,3}
                   for v in outside)

    proper(current)
    initial_words = [tuple(current[e] for e in ps) for ps in (ports[:6],ports[6:])]
    assert [flux(w) for w in initial_words] == [0,0]
    assert rim(initial_words[0]) is None
    assert flux(good['old_final_word']) == flux(good['new_final_word']) == 0
    assert rim(good['old_final_word']) is not None
    first = set(integers(re.search(r'\bdef route0[^\n]*:=\s*\[([^]]*)\]', proof)[1]))
    actual, = [set(p) for p in components(current, incidence, (1,2)) if ports[0] in p]
    assert actual == first
    current = [3-c if e in first else c for e,c in enumerate(current)]
    proper(current)
    first_words = [tuple(current[e] for e in ps) for ps in (ports[:6], ports[6:])]
    assert first_words == [(2,3,3,2,1,2), (3,2,1,3,3,3)]
    assert all(sum(c in (2,3) for c in w) == 5 for w in first_words)

    # This is a fixed rooted physical component, not a search for a history.
    second, = [set(p) for p in components(current, incidence, (2,3)) if ports[1] in p]
    second_contacts = [p for p,e in enumerate(ports) if e in second]
    assert second_contacts == [1,10]
    current = [5-c if e in second else c for e,c in enumerate(current)]
    proper(current)
    old_word = tuple(current[e] for e in ports[:6])
    new_word = tuple(current[e] for e in ports[6:])
    assert old_word == (2,2,3,2,1,2) and new_word == (3,2,1,3,2,3)
    assert flux(old_word) == flux(new_word) == 2
    rp = components(current, incidence, (1,3))
    boundary = [[p for p,e in enumerate(ports) if e in part] for part in rp]
    boundary = [p for p in boundary if p]
    assert {tuple(p) for p in boundary} == {(9,11), (6,8), (2,4)}
    assert all(all(p < 6 for p in ps) or all(p >= 6 for p in ps) for ps in boundary)

    # Every union of these actual boundary components preserves each hole's
    # nonzero flux. Closed components cannot change either boundary word.
    for mask in range(1 << len(boundary)):
        selected = {p for i,ps in enumerate(boundary) if mask & (1 << i) for p in ps}
        after = [4-current[e] if p in selected else current[e] for p,e in enumerate(ports)]
        assert flux(after[:6]) == flux(after[6:]) == 2
    # The two possible single old-end changes also fail the direct rim test.
    for p in (2,4):
        w = tuple(4-c if i == p else c for i,c in enumerate(old_word))
        assert rim(w) is None

    raw = json.loads(INPUT.read_text())
    H = {int(v): ns for v,ns in raw['smaller_rotation'].items()}
    layout = expanded_layout(raw['path'], raw['ports'])
    G, old_core = insert(H, raw['path'], raw['ports'], layout)
    original, faces, _ = class_check(G)
    assert min(map(len, faces)) == 5
    small_stubs = [edge(*p) for p in raw['ports']]
    large_stubs = [edge(old_core[layout[1][p]],w) for p,(_,w) in enumerate(raw['ports'])]
    replace = dict(zip(small_stubs,large_stubs))
    physical_edges = [replace.get(edge(*e),edge(*e)) for e in raw['exterior_edges']]
    values = dict(zip(physical_edges,current))
    old_path, = [set(p) for p in rp if ports[2] in p]
    assert ports[4] in old_path
    path_vertices = set.union(*(incidence[e] for e in old_path))
    side = path_vertices | set(old_core)
    assert not path_vertices & (set(old_core) | cut_core)
    separator = {edge(v,w) for v,ns in G.items() for w in ns if (v in side) != (w in side)}
    assert len(separator) == 11
    assert separator <= values.keys() and {values[e] for e in separator} == {2}
    assert nx.is_connected(original.subgraph(side))
    assert nx.is_connected(original.subgraph(set(G)-side))
    assert nx.cycle_basis(original.subgraph(side))
    assert nx.cycle_basis(original.subgraph(set(G)-side))

    A, B = set(good['source_original_faces']), set(good['target_original_faces'])
    T = set(good['geometric_site_faces'])
    assert T <= A and not T & B
    added, removed = B-A, A-B
    nonlocal_term = len(added)-len(removed-T)
    assert len(B) == len(A)-2+nonlocal_term
    assert len(added) == len(removed-T) == 5 and nonlocal_term == 0
    files = [Path(__file__), INPUT, PROOF, SOURCE,
             HERE/'check_p2_defect_relocation.py',
             HERE/'p2-defect-relocation-measurements.json',
             HERE/'check_l0_facial_history_obstruction.py']
    return dict(
        classification='Independent physical replay of one bad second choice; existential relocation and weak P2 remain open',
        first_BP_active_ports_per_hole=[5,5],
        parity_guarantees_some_BP_crossing=True,
        parity_supplies_required_endpoint=False,
        equal_zero_flux_fields_have_different_old_rim_extension=True,
        flux_observation_reflects_compatible_cap_witnesses=False,
        first_component_edges=sorted(first),
        second_component_edges=sorted(second), second_contacts=second_contacts,
        old_word=old_word, new_word=new_word,
        RP_boundary_components=boundary, RP_cross_hole_components=0,
        every_RP_component_union_preserves_nonzero_hole_flux=True,
        original_vertices=len(G), minimum_face_length=5, original_internal_six=True,
        original_vertex_side=sorted(side), original_edge_cut=sorted(separator),
        cyclic_separator_edges=11, cut_colour=2, both_shores_connected_and_cyclic=True,
        five_cut_triviality_does_not_exclude_this_separator=True,
        retained62_absence=False, globally_minimum_P2_witness=False,
        successful_alternative_second_choice_exists=True,
        existing_uniform_selector_refuted=False,
        full_minimum_constrained_supplier_refuted=False,
        failed_weaker_implication='Any second cross-hole choice permits an annihilating third-pair crossing',
        good_transport_source_faces=8, good_transport_target_faces=6,
        good_transport_removed_faces=sorted(removed),good_transport_added_faces=sorted(added),
        rank_identity='target = source - 2 + added - removed_other_than_target_pair',
        good_transport_nonlocal_rank_term=nonlocal_term,
        general_nonlocal_rank_bound_proved=False,
        new_graph_inputs=0,new_literal_exterior_field_tables=0,
        colouring_class_or_history_search=False,
        P2_proved=False,P2_refuted=False,unconditional_certificate_saving=0,
        source_sha256={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()
                       for p in files})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    args = parser.parse_args()
    result = json.loads(json.dumps(replay()))
    if args.check:
        assert result == json.loads(RECEIPT.read_text()), 'Supply receipt differs.'
    else:
        RECEIPT.write_text(json.dumps(result,indent=2)+'\n')
    print('P2 supply diagnostic: PASS; one bad second choice leaves an11-edge cyclic cut; a successful alternative remains.')


if __name__ == '__main__':
    main()
