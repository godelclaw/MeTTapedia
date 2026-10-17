"""Replay the compact count arithmetic and its preserved native source window.

The program checks exact integers and literal graph incidences. The uniform
physical class-selection theorem is checked separately by Lean. This replay
does not enumerate exterior colourings or supply a universal native bridge.
"""
from pathlib import Path
import argparse
import ast
import hashlib
import json
import re

from check_branched_constructor_repair import ordered_ports
from check_l0_facial_history_obstruction import components, edge

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
LEAN = ROOT / "lean/mettapedia/Mettapedia/GraphTheory/FourColor"
RECEIPT = HERE / "l0-blue-class-counts-replay.json"


def array(source, name):
    text = re.search(r"^def " + name + r" : Array Nat := #(\[[^\n]*\])$", source, re.M).group(1)
    return ast.literal_eval(text)


def noncrossing(mate):
    chords = [(a, b) for a, b in enumerate(mate) if a < b]
    return not any(a < c < b < d or c < a < d < b for a, b in chords for c, d in chords)


def replay():
    certificate = (LEAN / "L0BlueCountCertificate.lean").read_text()
    rows_source = (LEAN / "L0BlueCountRows.lean").read_text()
    profiles = [[(n // 4**i) % 4 for i in range(27)] for n in array(certificate, "profileData")]
    variables = []
    for n in array(certificate, "variableData"):
        variables.append((n % 2, (n // 2) % 16, (n // 32) % 4,
                          tuple((n // 128 // 9**i) % 9 for i in range(9))))
    rows = []
    left, right, negative = [], [], False
    for n in array(certificate, "rowData"):
        if n == 195:
            rows.append((left, right)); left, right, negative = [], [], False
        elif n == 194:
            negative = True
        else:
            (right if negative else left).append(n)
    assert not left and not right and not negative
    slack = array(certificate, "slackData")
    distinguished = int(re.search(r"^def distinguished : Nat := (\d+)$", certificate, re.M).group(1))
    balance = [0] * len(variables)
    for left, right in rows:
        for v in left: balance[v] += 1
        for v in right: balance[v] -= 1
    expected = [0] * len(variables); expected[distinguished] = 1
    for v in slack: expected[v] += 1
    assert balance == expected and distinguished == 7 and variables[7][:2] == (0, 9)
    widths = [3, 4, 2, 18, 9, 1, 8, 8, 2, 29, 4, 2]
    shifts = [sum(widths[:i]) for i in range(12)]
    commands = [[(n // 2**s) % 2**w for s, w in zip(shifts, widths)]
                for n in array(rows_source, "commandData")]
    assert len(profiles) == 16 and len(variables) == 194 and len(rows) == len(commands) == 102
    kinds = {k: sum(c[0] == k for c in commands) for k in range(5)}
    assert kinds == {0: 20, 1: 3, 2: 4, 3: 41, 4: 34}

    # The same pinned forty-vertex source; no new input or colouring search.
    input_path = HERE / "l0-red-closing-input.json"
    given = json.loads(input_path.read_text())
    source_path = HERE / given["source_fixture"]
    assert hashlib.sha256(source_path.read_bytes()).hexdigest() == given["source_sha256"]
    source = json.loads(source_path.read_text())
    rotation = {int(v): list(ws) for v, ws in source["smaller_rotation"].items()}
    path = given["path"]; native_ports = ordered_ports(rotation, path)
    retained = set(rotation) - set(path)
    native_edges = sorted({edge(v, w) for v in retained for w in rotation[v] if w in retained})
    native_edges += [edge(*p) for p in native_ports]
    blue = next(f["initial_field"] for f in given["fields"] if f["closing_colour"] == "blue")
    values = dict(zip(native_edges, blue))
    values.update({edge(path[i], path[i + 1]): c for i, c in enumerate((3, 2, 1))})
    assert all({values[edge(v, w)] for w in ws} == {1, 2, 3} for v, ws in rotation.items())

    def rotate(d):
        return d[0], rotation[d[0]][(rotation[d[0]].index(d[1]) + 1) % 3]

    def nxt(d):
        return rotate(d)[::-1]

    root = tuple(given["root"])
    a = rotate(root)[::-1]; b = nxt(a); c = nxt(b)
    f = rotate(root[::-1])[::-1]; g = nxt(f); h = nxt(g)
    x = rotate(rotate(rotate(rotate(a))[::-1])); y = rotate(rotate(x))[::-1]; z = rotate(rotate(y))[::-1]
    bases = [rotate(rotate(root)), a, b, c, rotate(rotate(root[::-1])), f, g, h, x, y, z,
             rotate(rotate(b))[::-1], rotate(y)[::-1]]
    frame = [d[0] for d in bases]
    assert len(set(frame)) == 13 and [frame[i] for i in (1, 8, 9, 10)] == path

    def dart(v, s):
        d = bases[v]
        for _ in range(s): d = rotate(d)
        return d

    slots = [(7, 2), (6, 2), (5, 2), (3, 2), (11, 1), (12, 2), (10, 1), (10, 2), (8, 0)]
    q_darts = [dart(*s) for s in slots]
    core, outside = set(frame), set(rotation) - set(frame)
    assert all(v in core and w in outside for v, w in q_darts)
    assert set(q_darts) == {(v, w) for v in core for w in rotation[v] if w in outside}
    returns = []
    for d in q_darts:
        following = rotate(d)
        while following[1] in core: following = rotate(following[::-1])
        returns.append(q_darts.index(following))
    assert returns == list(range(1, 9)) + [0]
    seen = {min(outside)}; queue = sorted(seen)
    for v in queue:
        for w in rotation[v]:
            if w in outside and w not in seen: seen.add(w); queue.append(w)
    assert seen == outside

    local_vertices = [frame[i] for i in (0, 2, 3, 4, 5, 6, 7, 11, 12)]
    local_set = set(local_vertices)
    starts, ends = [0, 0, 1, 2, 3, 4, 5, 1, 7], [6, 3, 2, 3, 4, 5, 6, 7, 8]
    local_edges = [edge(local_vertices[a], local_vertices[b]) for a, b in zip(starts, ends)]
    tokens = local_edges + [edge(*d) for d in q_darts[:6]] + [edge(*native_ports[i]) for i in (0, 1, 5)]
    root_colours = [values[tokens[i]] for i in (0, 1, 17)]
    assert len(set(root_colours)) == 3
    gauge = {c: i + 1 for i, c in enumerate(root_colours)}
    local_word = [gauge[values[e]] for e in tokens]
    q_word = [gauge[values[edge(*d)]] for d in q_darts]
    assert local_word + q_word == profiles[9]
    outside_edges = sorted({edge(v, w) for v in outside for w in rotation[v] if w in outside})
    assert {e for e in native_edges[:-6]} == set(local_edges + outside_edges + tokens[9:15])
    assert {edge(*p) for p in native_ports} == set(tokens[15:] + [edge(*d) for d in q_darts[6:]])
    assert set(local_vertices) | outside == retained and not (local_set & outside)
    exterior_edges = outside_edges + [edge(*d) for d in q_darts]
    inc = [set(e) & outside for e in exterior_edges]
    exterior_field = tuple(gauge[values[e]] for e in exterior_edges)
    assert all({exterior_field[i] for i, vs in enumerate(inc) if v in vs} == {1, 2, 3} for v in outside)
    actual_mates = []
    for pair in ((1, 2), (1, 3), (2, 3)):
        mate = list(range(9))
        for part in components(exterior_field, inc, pair):
            contacts = sorted(i - len(outside_edges) for i in part if i >= len(outside_edges))
            assert len(contacts) in (0, 2)
            if contacts:
                a, b = contacts; mate[a] = b; mate[b] = a
        assert noncrossing(mate)
        actual_mates.append(mate)
    return {
        "classification": "EXACT_STATIC_COUNT_ARITHMETIC_AND_LITERAL_SOURCE_REPLAY",
        "kernel_selection_theorem": "L0BlueWindowSelection.reachable_ready",
        "local_profiles": len(profiles), "count_variables": len(variables), "balance_rows": len(rows),
        "row_kinds": {"partition": kinds[0], "local_ready": kinds[1], "local_equal": kinds[2],
                      "sewn_ready": kinds[3], "sewn_equal": kinds[4]},
        "distinguished_variable": distinguished, "blue_profile": variables[distinguished][1],
        "nonnegative_slack_terms": len(slack), "exact_nonnegative_cancellation": True,
        "source_vertices": len(rotation), "source_patch_vertices": len(core),
        "local_native_vertices": len(local_vertices), "outside_vertices": len(outside),
        "outside_connected": True, "source_patch_ports_exposed": True,
        "ordered_nine_contact_return": returns, "native_series_incidence_equality": True,
        "same_source_field_supplies_blue_input": True, "actual_input_outside_mates": actual_mates,
        "native_source_factorisation_kernel_checked": False,
        "universal_native_L0_proved": False, "new_graph_inputs": 0,
        "new_colouring_models": 0, "new_colouring_orbit_tables": 0,
        "input_sha256": hashlib.sha256(input_path.read_bytes()).hexdigest(),
        "certificate_source_sha256": hashlib.sha256(certificate.encode()).hexdigest(),
        "instruction_source_sha256": hashlib.sha256(rows_source.encode()).hexdigest(),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    encoded = json.dumps(replay(), indent=2, sort_keys=True) + "\n"
    if parser.parse_args().check:
        assert RECEIPT.read_text() == encoded, "stale blue class-count receipt"
    else:
        RECEIPT.write_text(encoded)
    print("Blue class-count replay passed: 102 exact balances, native nine-contact window, "
          "same complete input field; no colouring enumeration.")


if __name__ == "__main__":
    main()
