"""Replay failure of one-contact supply from the two local lock packets.

The source, both complete fields and marked phase are already retained.
All current cross-pair components are recomputed, including closed ones.
This rejects the local one-contact implication, not permanent classwise
blocking or L0. A multiple-contact growing exchange is also retained.
"""
from pathlib import Path
import argparse
import hashlib
import json

from check_branched_constructor_repair import edge, old_path_field
from check_l0_facial_history_obstruction import components
from check_l0_union_confinement import replay as replay_native

HERE = Path(__file__).resolve().parent
INPUT = HERE / "l0-source-parity-return-input.json"
RECEIPT = HERE / "l0-larger-contacts-replay.json"


def replay():
    native = replay_native()
    raw = json.loads(INPUT.read_text())
    rotation = {int(v): ws for v, ws in raw["smaller_rotation"].items()}
    path = raw["path"]
    ports = raw["ports"]
    kept = set(rotation) - set(path)
    edges = list(map(tuple, raw["exterior_edges"]))
    incidence = [set(e) & kept for e in edges]
    original = tuple(raw["initial_field"])
    command = raw["return_history"][0]
    marked_native = set(command["chain"])
    assert command["pair"] == [1, 2]
    assert marked_native in list(map(set, components(original, incidence, (1, 2))))
    partner = tuple(3 - c if i in marked_native else c for i, c in enumerate(original))
    source_edges = edges + [edge(path[i], path[i + 1]) for i in range(3)]
    source_incidence = list(map(set, source_edges))
    assert len(source_edges) == 87 and len(set(source_edges)) == 87
    expected_packets = [
        [[5, 1, 2, 4, 3, 0], [0, 5, 4, 3, 2, 1], [1, 0, 3, 2, 4, 5]],
        [[5, 1, 2, 4, 3, 0], [4, 2, 1, 3, 0, 5], [0, 5, 3, 2, 4, 1]],
    ]
    assert native["canonical_C_and_marked_D_packets_program_checked"] == expected_packets

    def proper(field, inc):
        return all({field[i] for i, ends in enumerate(inc) if v in ends} == {1, 2, 3}
                   for v in set().union(*inc))

    phases = []
    for label, field in [("C", original), ("D", partner)]:
        internal = old_path_field(path, ports, field[-6:])
        assert internal is not None
        assert [internal[source_edges[84 + i]] for i in range(3)] == [3, 2, 1]
        assignment = dict(zip(edges, field)) | internal
        complete = tuple(assignment[e] for e in source_edges)
        assert proper(field, incidence) and proper(complete, source_incidence)
        marked = next(set(c) for c in components(complete, source_incidence, (1, 2)) if 78 in c)
        assert len(marked) == 30
        readings = []
        for pair in [(1, 3), (2, 3)]:
            for part in sorted(components(field, incidence, pair), key=min):
                chosen = set(part)
                if any(i >= 78 for i in chosen) or not marked & chosen:
                    continue
                assert chosen in list(map(set, components(complete, source_incidence, pair)))
                changed = tuple(sum(pair) - c if i in chosen else c
                                for i, c in enumerate(complete))
                assert proper(changed, source_incidence)
                assert all(changed[i] == complete[i] for i, e in enumerate(source_edges)
                           if set(e) & set(path))
                current = next(set(c) for c in components(changed, source_incidence, (1, 2)) if 78 in c)
                readings.append({"pair": list(pair), "component_edges": len(chosen),
                                 "contacts": sorted(marked & chosen),
                                 "contact_count": len(marked & chosen),
                                 "new_root_edges": len(current),
                                 "growth": len(current) - len(marked)})
        phases.append({"phase": label, "word": list(field[-6:]),
                       "marked_edges": len(marked), "closed_cross_components": readings})
    assert [[(c["pair"], c["contact_count"], c["new_root_edges"])
             for c in phase["closed_cross_components"]] for phase in phases] == [
        [([2, 3], 10, 8)], [([1, 3], 10, 8), ([2, 3], 9, 42)]]
    return {
        "candidate_refuted": "Native geometry and the two complete canonical C/D lock packets force a boundary-free cross component with exactly one contact on the marked source red/blue cycle in one of those two phases.",
        "source_fixture": INPUT.name,
        "source_vertices": 58,
        "larger_vertices": 62,
        "colour_indexing": "Program1/2/3 denotes red/blue/purple; the existing Lean incidence fixture uses0/1/2.",
        "canonical_packets": expected_packets,
        "phases": phases,
        "one_contact_supplied": False,
        "multiple_contact_growth_available": True,
        "old_path_and_ports_fixed": True,
        "separate_rim_repair_retained": True,
        "scope": "Independent program replay on one existing admitted native site. All closed cross components meeting the marked cycle are listed in each of the two specified actual fields. Other histories, other phases and global class hypotheses are not excluded.",
        "permanent_blocking_exhibited": False,
        "unrestricted_L0_refuted": False,
        "new_graph_inputs": 0,
        "new_literal_colour_fields": 0,
        "new_colouring_orbit_table_bytes": 0,
        "input_sha256": hashlib.sha256(INPUT.read_bytes()).hexdigest(),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = replay()
    if args.check:
        assert json.loads(RECEIPT.read_text()) == result, "Stale larger-contact receipt"
    else:
        RECEIPT.write_text(json.dumps(result, indent=2) + "\n")
    print("Larger-contact replay passed: no one-contact exchange in either locked phase; "
          "actual nine-contact exchange grows30to42. Universal L0 remains open.")


if __name__ == "__main__":
    main()
