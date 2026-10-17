"""Replay the blue closing-cycle preparation and its exact red consumer.

The initial blue field is derived by one whole source switch from the
existing red fixture. Preparation returns that identical complete red
field. Its two actual repair components reconstruct the literal larger
map. No new graph, literal field or colouring census is retained.
"""
from pathlib import Path
import argparse
import hashlib
import json

from check_l0_red_closing import replay as replay_red
from check_l0_blue_core import replay as replay_blue_core
from check_l0_facial_history_obstruction import components, edge
from check_branched_constructor_repair import expanded_layout, insert, ordered_ports

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
INPUT = HERE / "l0-red-closing-input.json"
RECEIPT = HERE / "l0-blue-preparation-replay.json"
PROOF = ROOT / "lean/mettapedia/Mettapedia/GraphTheory/FourColor/L0BlueClosingPreparation.lean"


def replay():
    checked_red = replay_red()
    replay_blue_core()
    given = json.loads(INPUT.read_text())
    source = HERE / given["source_fixture"]
    assert hashlib.sha256(source.read_bytes()).hexdigest() == given["source_sha256"]
    raw = json.loads(source.read_text())
    old = {int(v): ws for v, ws in raw["smaller_rotation"].items()}
    path = given["path"]
    ports = ordered_ports(old, path)
    target, _ = insert(old, path, ports, expanded_layout(path, ports))
    kept = set(old) - set(path)
    exterior = sorted({edge(v, w) for v in kept for w in old[v] if w in kept})
    exterior += [edge(*p) for p in ports]
    incidence = [set(e) & kept for e in exterior]
    red = tuple(next(r["initial_field"] for r in given["fields"] if r["closing_colour"] == "red"))
    reference_blue = tuple(next(r["initial_field"] for r in given["fields"] if r["closing_colour"] == "blue"))
    internal = {edge(path[i], path[i + 1]): c for i, c in enumerate((3, 2, 1))}
    red_values = dict(zip(exterior, red)) | internal
    blue_values = dict(zip(exterior, reference_blue)) | internal
    source_edges = sorted(red_values)
    source_incidence = list(map(set, source_edges))
    full_red = tuple(red_values[e] for e in source_edges)

    def proper(field, inc):
        return all({field[i] for i, ends in enumerate(inc) if v in ends} == {1, 2, 3}
                   for v in set().union(*inc))

    def switched(field, pair, part):
        return tuple(sum(pair) - c if i in part else c for i, c in enumerate(field))

    closing = source_edges.index((44, 51))
    middle = source_edges.index(edge(path[1], path[2]))
    closing_cycle = next(set(c) for c in components(full_red, source_incidence, (1, 2)) if closing in c)
    assert middle not in closing_cycle and len(closing_cycle) == 20
    assert all(not (set(source_edges[i]) & set(path)) for i in closing_cycle)
    full_blue = switched(full_red, (1, 2), closing_cycle)
    assert proper(full_blue, source_incidence)
    assert closing_cycle in list(map(set, components(full_blue, source_incidence, (1, 2))))
    trace = {21, 22, 18, 19, 20, 27, 26, 25, 23, 12, 13, 44, 51}
    fixed = [i for i, e in enumerate(source_edges) if set(e) & trace]
    assert len(fixed) == 24
    assert all(full_blue[i] == blue_values[source_edges[i]] for i in fixed)
    blue = tuple(full_blue[source_edges.index(e)] for e in exterior)
    chosen = {i for i, e in enumerate(exterior) if source_edges.index(e) in closing_cycle}
    assert chosen in list(map(set, components(blue, incidence, (1, 2))))
    assert all(i < len(exterior) - 6 for i in chosen)
    current = switched(blue, (1, 2), chosen)
    assert current == red
    history = [{"pair": [1, 2], "edges": len(chosen), "ports": []}]
    for pair in ((1, 2), (1, 3)):
        part = next(set(c) for c in components(current, incidence, pair) if len(exterior) - 6 in c)
        history.append({"pair": list(pair), "edges": len(part),
                        "ports": sorted(i - (len(exterior) - 6) for i in part if i >= len(exterior) - 6)})
        current = switched(current, pair, part)
        assert proper(current, incidence)
    assert [step["edges"] for step in history] == [20, 8, 4]
    assert current[-6:] == (3, 1, 3, 2, 1, 2)
    owners = [target[v][old[v].index(u)] for u, v in ports]
    cycle = [owners[0], None, owners[1], owners[2], owners[3], None, owners[4], owners[5]]
    extra = set(target) - kept - set(owners)
    cycle[1] = next(v for v in extra if cycle[0] in target[v] and cycle[2] in target[v])
    cycle[5] = next(v for v in extra if v != cycle[1])
    full = dict(zip(exterior[:-6], current[:-6]))
    full.update((edge(owners[i], ports[i][1]), current[-6 + i]) for i in range(6))
    rim = [2, 3, 2, 1, 3, 2, 3, 1, 1]
    full.update((edge(cycle[i], cycle[(i + 1) % 8]), rim[i]) for i in range(8))
    full[edge(cycle[1], cycle[5])] = rim[8]
    assert set(full) == {edge(v, w) for v, ws in target.items() for w in ws}
    assert all({full[edge(v, w)] for w in ws} == {1, 2, 3} for v, ws in target.items())
    return {
        "source_fixture": INPUT.name,
        "source_vertices": len(old), "larger_vertices": len(target),
        "source_geometry": checked_red["native_endpoints"],
        "blue_profile_source_edges": len(fixed),
        "closing_edge": [44, 51], "middle_edge": list(edge(path[1], path[2])),
        "closing_component_misses_middle": True,
        "all_source_edges_touching_old_path_fixed": True,
        "preparation_returns_identical_existing_red_field": True,
        "actual_native_component_history": history,
        "terminal_word": list(current[-6:]), "literal_rim_edges": rim,
        "complete_larger_colouring_checked": True,
        "new_graph_inputs": 0, "new_literal_colour_fields": 0,
        "new_colouring_orbit_table_bytes": 0,
        "scope": "Independent physical replay of one derived input on the existing native geometry. Uniform preparation, exact red-profile transport, repair-or-connection dichotomy and its blocked-class consumer are separate Lean theorems. The connected-middle branch remains unresolved.",
        "input_sha256": hashlib.sha256(INPUT.read_bytes()).hexdigest(),
        "proof_sha256": hashlib.sha256(PROOF.read_bytes()).hexdigest(),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = replay()
    if args.check:
        assert json.loads(RECEIPT.read_text()) == result, "Stale preparation receipt"
    else:
        RECEIPT.write_text(json.dumps(result, indent=2) + "\n")
    print("Blue preparation replay passed: actual 20-edge switch returns the identical red field; "
          "its 8-edge and 4-edge repairs colour the complete larger map. Connected-middle case open.")


if __name__ == "__main__":
    main()
