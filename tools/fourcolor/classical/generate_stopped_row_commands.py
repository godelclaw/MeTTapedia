#!/usr/bin/env python3
"""Emit compact, untrusted inputs for physical stopped-row repair replay.

The generated Lean declarations check the literal deletion, incidence
pullback, smaller colouring, shared stages and full reconstruction. The
emitter does not search for repair choices or supply new Lean axioms.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

import stopped_row_repair_probe as repair
from alternating_lobe_probe import data
from generate_dual_truncate_certificates import byte_table, decoded_table, paged_table, rotation_tables, u16

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
MODULES = {"ChordedC32": "StoppedRowChordedRepair", "Residual228": "StoppedRowResidualRepair"}
PAIR_NAMES = {(1, 2): "redBlue", (1, 3): "redPurple", (2, 3): "bluePurple"}


def rotation_code(name, rotation):
    tables = rotation_tables(rotation)
    out = ""
    for role in ("neighbours", "incidence", "mates", "representatives"):
        out += paged_table(name + role.capitalize(), tables[role])
    out += (f"def {name} : Code {tables['vertices']} {tables['edges']} where\n"
            f"  neighbours := {name}Neighbours\n  edges := {name}Incidence\n"
            f"  mates := {name}Mates\n  representatives := {name}Representatives\n\n"
            f"theorem {name}_valid : {name}.Valid := by decide +kernel\n\n")
    return out, tables


def emit(case):
    identifier = case["id"]
    if identifier not in MODULES or case["shift"] != 1:
        raise ValueError("Only the two declared one-port consumers are admitted.")
    rotation = case["source_rotation"]
    assert hashlib.sha256(rotation.encode()).hexdigest() == case["source_rotation_sha256"]
    graph, alpha, rho, faces = data(rotation)
    row = case["row"]
    cut = set(row)
    assert len(cut) == len(row) and len(row) % 2 == 0
    small, left, right, cyclic, geometry = repair.small_map(graph, rho, row, 1)
    assert geometry["simple_cubic"] and geometry["connected"]
    assert not geometry["bridges"] and geometry["euler"] == 2
    smaller_colouring = {(u, v): c for u, v, c in case["smaller_colouring"]}
    assert repair.proper(small, smaller_colouring)
    state = repair.open_state(graph, row, smaller_colouring, left, right, 1)
    repair.validate_open(graph, row, state)

    source_tables = rotation_tables(rotation)
    source_rows = source_tables["rows"]
    source_edges = sorted({repair.edge(*d) for d in source_tables["darts"]})
    original = sorted(set(graph) - cut)
    inverse = {v: i for i, v in enumerate(original)}
    width = len(row) // 2
    redirect = {}
    for i in range(width):
        j = (i + 1) % width
        redirect[left[i], row[2*i]] = right[j]
        redirect[right[j], row[2*j+1]] = left[i]
    small_rows = [[inverse[redirect.get((v, w), w)] for w in source_rows[v]] for v in original]
    small_rotation = ";".join(",".join(map(str, neighbours)) for neighbours in small_rows)
    small_code, small_tables = rotation_code("small", small_rotation)
    small_edges = sorted({repair.edge(*d) for d in small_tables["darts"]})
    small_numbers = {e: i for i, e in enumerate(small_edges)}
    small_word = [smaller_colouring[repair.edge(original[u], original[v])] for u, v in small_edges]
    chart = [inverse[v] if v not in cut else row.index(v) for v in range(len(graph))]
    ports = [3*state[1][j][0] + source_rows[state[1][j][0]].index(v) for j, v in enumerate(row)]
    edge_map = []
    for u, v in source_edges:
        if u not in cut:
            new = redirect.get((u, v), v)
            edge_map.append(small_numbers[repair.edge(inverse[u], inverse[new])])
        elif v not in cut:
            new = redirect.get((v, u), u)
            edge_map.append(small_numbers[repair.edge(inverse[v], inverse[new])])
        else:
            edge_map.append(0)
    assert all(small_word[edge_map[i]] == state[0].get(e, next(
        (c for j, (v, c) in state[1].items() if repair.edge(v, row[j]) == e),
        small_word[edge_map[i]])) for i, e in enumerate(source_edges))

    flags = []
    outputs = []
    for stage in case["stages"]:
        pair = tuple(stage["pair"])
        assert pair in PAIR_NAMES
        actual = {}
        for end, action in repair.actions(state):
            if tuple(action["pair"]) == pair:
                edges = tuple(sorted(e for e in state[0] if state[0][e] != end[0][e]))
                actual[edges, tuple(action["ports"])] = end
        selected_vertices = set()
        next_edges, next_ports = dict(state[0]), dict(state[1])
        used = set()
        for component in stage["components"]:
            key = tuple(sorted(tuple(e) for e in component["edges"])), tuple(sorted(component["ports"]))
            assert key in actual and key not in used
            used.add(key)
            for e in key[0]:
                selected_vertices.update(e)
                next_edges[e] ^= pair[0] ^ pair[1]
            for j in key[1]:
                v, c = next_ports[j]
                selected_vertices.add(v)
                next_ports[j] = (v, c ^ pair[0] ^ pair[1])
        assert not selected_vertices & cut
        flags.append([int(v in selected_vertices) for v in range(len(graph))])
        state = next_edges, next_ports
        repair.validate_open(graph, row, state)
        word = dict(state[0])
        word.update({repair.edge(row[j], v): c for j, (v, c) in state[1].items()})
        outputs.append([word.get(e, 0) for e in source_edges])
    final = repair.reconstruct(graph, row, state)
    assert final is not None and repair.proper(graph, final)

    imports = "import Mettapedia.GraphTheory.FourColor.StoppedRowCommandCheck\n"
    if identifier == "Residual228":
        imports += "import Mettapedia.GraphTheory.FourColor.DualTruncateResidualCertificate2\n"
    out = imports + ("\n/-! A literal smaller-map input and a compact supplied joint repair.\n"
        "Every original retained incidence is checked. This finite consumer\n"
        "does not assert a universal repair or a uniform stage bound. -/\n\n"
        "set_option maxRecDepth 100000\nset_option maxHeartbeats 12000000\n\n"
        f"namespace Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.{identifier}\n\n"
        "open CubicRotationByteCertificate StoppedRowCommandCheck\n"
        "open RotationPatchCommands RotationPatchKempe\n"
        "open GoertzelV24HexagonPairingTargetAwareBoundary\n\n")
    if identifier == "Residual228":
        certificate = REPO / "lean/mettapedia/Mettapedia/GraphTheory/FourColor/DualTruncateResidualCertificate2.lean"
        text = certificate.read_text()
        for table, role in [("targetNeighbours", "neighbours"), ("targetIncidence", "incidence"),
                            ("targetMates", "mates"), ("targetRepresentatives", "representatives")]:
            values = source_tables[role]
            assert decoded_table(text, table) == [values[i] + 256*values[i+1] for i in range(0, len(values), 2)]
        out += ("abbrev source := DualTruncateResidualCertificates.Residual2.target\n"
                "theorem source_valid : source.Valid := DualTruncateResidualCertificates.Residual2.target_valid\n\n")
    else:
        source_code, _ = rotation_code("source", rotation)
        out += source_code
    out += small_code
    out += byte_table("keepWord", [int(v not in cut) for v in range(len(graph))])
    for name, values in [("chart", chart), ("embedding", original), ("row", row), ("ports", ports), ("edgeMap", edge_map)]:
        out += paged_table(name, u16(values))
    out += byte_table("smallWord", small_word)
    out += (f"def keep : Fin {len(graph)} → Prop := retained keepWord\n"
            "abbrev RS := source.rotation source_valid\n\n"
            f"theorem literal_deletion : LiteralDeletion source small keep {width} chart embedding row ports := by\n"
            "  decide +kernel\n\n"
            "theorem smaller_proper : StarProper small (fun _ => True) (field smallWord) := by\n"
            "  decide +kernel\n\n"
            "theorem incidence : IncidencePullback source small keep chart edgeMap := by decide +kernel\n\n"
            "def smallerColouring : (small.rotation small_valid).EdgeColoring Color :=\n"
            "  colouringOfLocal (small.rotation small_valid) (field smallWord)\n"
            "    (starProper_local small small_valid _ _ smaller_proper)\n\n"
            "theorem smaller_tait : (small.rotation small_valid).IsTaitEdgeColoring smallerColouring :=\n"
            "  colouringOfLocal_tait (small.rotation small_valid) _\n"
            "    (starProper_local small small_valid _ _ smaller_proper)\n\n"
            f"def start : Fin {len(source_edges)} → Color := pullback edgeMap\n"
            f"  (field smallWord : Fin {len(small_edges)} → Color)\n\n"
            "theorem start_proper : LocalProper RS keep start :=\n"
            "  pullback_proper source source_valid small keep chart edgeMap (field smallWord) incidence smaller_proper\n\n")
    # The instance is needed before finite admission checks and declaration elaboration.
    out = out.replace("abbrev RS := source.rotation source_valid\n\n",
        "abbrev RS := source.rotation source_valid\n"
        "instance : DecidablePred keep := fun v => inferInstanceAs (Decidable (retained keepWord v))\n\n")
    for i, (stage, selected_word, output_word) in enumerate(zip(case["stages"], flags, outputs), 1):
        out += byte_table(f"flags{i}", selected_word)
        out += byte_table(f"output{i}", output_word)
        pair_name = PAIR_NAMES[tuple(stage["pair"])]
        previous = "start" if i == 1 else f"field output{i-1}"
        out += (f"theorem stage{i} : Admitted RS keep ({previous}) (field output{i})\n"
                f"    .{pair_name} (selected flags{i}) := by decide +kernel\n\n"
                f"theorem proper{i} : LocalProper RS keep (field output{i}) :=\n"
                f"  admitted_proper RS keep _ _ _ _ stage{i} {('start_proper' if i == 1 else 'proper'+str(i-1))}\n\n"
                f"theorem physical{i} : PhysicalStage source source_valid keep\n"
                f"    ({previous}) (field output{i}) .{pair_name} :=\n"
                f"  stage_physical source source_valid keep ({previous}) (field output{i})\n"
                f"    .{pair_name} (selected flags{i}) stage{i}\n\n")
    out += byte_table("reconstructedWord", [final[e] for e in source_edges])
    out += ("theorem reconstructed_proper : StarProper source (fun _ => True) (field reconstructedWord) := by\n"
            "  decide +kernel\n\n"
            f"theorem retained_reconstruction : Retains source keep (field output{len(outputs)})\n"
            "    (field reconstructedWord) := by decide +kernel\n\n"
            "def reconstructed : RS.EdgeColoring Color := colouringOfLocal RS\n"
            "  (field reconstructedWord) (starProper_local source source_valid _ _ reconstructed_proper)\n\n"
            "theorem reconstructed_tait : RS.IsTaitEdgeColoring reconstructed :=\n"
            "  colouringOfLocal_tait RS _ (starProper_local source source_valid _ _ reconstructed_proper)\n\n"
            f"theorem strict_decrease : Fintype.card (Fin {len(original)}) < Fintype.card (Fin {len(graph)}) :=\n"
            f"  literal_deletion_strict source small keep {width} chart embedding row ports literal_deletion\n\n")
    properties = [f"LiteralDeletion source small keep {width} chart embedding row ports",
                  "IncidencePullback source small keep chart edgeMap",
                  "(small.rotation small_valid).IsTaitEdgeColoring smallerColouring",
                  "LocalProper RS keep start"]
    witnesses = ["literal_deletion", "incidence", "smaller_tait", "start_proper"]
    for i, stage in enumerate(case["stages"], 1):
        previous = "start" if i == 1 else f"field output{i-1}"
        pair = PAIR_NAMES[tuple(stage["pair"])]
        properties.append(f"PhysicalStage source source_valid keep ({previous}) (field output{i}) .{pair}")
        witnesses.append(f"physical{i}")
    properties += [f"LocalProper RS keep (field output{len(outputs)})",
                   f"Retains source keep (field output{len(outputs)}) (field reconstructedWord)",
                   "RS.IsTaitEdgeColoring reconstructed",
                   f"Fintype.card (Fin {len(original)}) < Fintype.card (Fin {len(graph)})"]
    witnesses += [f"proper{len(outputs)}", "retained_reconstruction", "reconstructed_tait", "strict_decrease"]
    out += "theorem repair_result :\n    " + " ∧\n    ".join(properties) + " :=\n  ⟨" + ", ".join(witnesses) + "⟩\n\n"
    out += f"end Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.{identifier}\n"
    return MODULES[identifier] + ".lean", out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs", type=Path, default=HERE / "stopped-row-command-inputs.json")
    parser.add_argument("--output-directory", type=Path, required=True)
    parser.add_argument("--only", choices=MODULES)
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run without Python optimization: replay checks use assertions.")
    cases = json.loads(args.inputs.read_text())["cases"]
    args.output_directory.mkdir(parents=True, exist_ok=True)
    for case in cases:
        if args.only is not None and case["id"] != args.only:
            continue
        name, source = emit(case)
        (args.output_directory / name).write_text(source)
        print(name, "bytes", len(source.encode()))


if __name__ == "__main__":
    main()
