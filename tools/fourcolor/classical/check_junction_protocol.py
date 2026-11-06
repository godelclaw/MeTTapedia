#!/usr/bin/env python3
"""Replay complete grid-junction witnesses without a search solver."""
import argparse
import itertools
import json
import re
from pathlib import Path


def digit(base, word, index):
    return word // base**index % base


def read_data(path):
    text = path.read_text()
    scalar = {k: int(v) for k, v in re.findall(r"def (\w+) : ℕ := (\d+)", text)}
    functions = {}
    for name in ("witnessCode", "requiredCode"):
        body = text.split("def " + name, 1)[1].split("  | _ =>", 1)[0]
        functions[name] = {int(k): int(v) for k, v in re.findall(r"\| (\d+) => (\d+)", body)}
        assert set(functions[name]) == set(range(234))
    return scalar, functions


def check(source):
    scalar, functions = read_data(source / "JunctionFiveData.lean")
    patterns = {int(k): list(map(int, s)) for k, s in re.findall(
        r'\| (\d+) => "([0-3]+)"', (source / "JunctionStripPatterns.lean").read_text())}
    assert set(patterns) == set(range(13))
    phases = [0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5]
    starts = [0, 1, 3, 5, 8, 11]
    permutations = list(itertools.permutations(range(3)))
    directions = {(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)}
    vertices = []
    for v in range(97):
        point = digit(1024, scalar["pointWord"], v)
        vertices.append((point % 32 - 8, point // 32 - 8))
    assert len(set(vertices)) == 97
    edges = [(digit(16384, scalar["edgeWord"], i) % 128,
              digit(16384, scalar["edgeWord"], i) // 128) for i in range(249)]
    physical = [(v, w) for v in range(97) for w in range(v + 1, 97)
                if (vertices[w][0] - vertices[v][0], vertices[w][1] - vertices[v][1]) in directions]
    assert edges == physical
    sectors = [digit(4, scalar["sectorWord"], v) for v in range(97)]
    ports = [[digit(128, scalar["portWord"], 7*p+j) for j in range(7)] for p in range(3)]
    assert len(set(sum(ports, []))) == 21
    for state, word in patterns.items():
        assert len(word) == 21
        for x in range(3):
            assert word[7*x] == x and word[7*x+6] == permutations[phases[state]][x]
            assert all(word[7*x+y] != word[7*x+y+1] for y in range(6))
            assert all(word[7*x+y] != word[7*((x+1)%3)+y] for y in range(7))
            assert all(word[7*x+y+1] != word[7*((x+1)%3)+y] for y in range(6))
    checked = 0
    for context in range(108):
        sigma, first, second = context//36, context//6 % 6, context % 6
        palettes = [(0, 1, 2), permutations[first], permutations[second]]
        port_phases = [digit(8, scalar["phaseWord"], 3*context+p) for p in range(3)]
        assert all(p < 6 for p in port_phases)
        for state in range(13):
            if phases[state] != port_phases[0]:
                continue
            row = digit(256, scalar["offsetWord"], context) + state - starts[port_phases[0]]
            assert 0 <= row < 234
            outputs = [starts[port_phases[p+1]] + digit(4, scalar["outputWord"], 2*row+p)
                       for p in range(2)]
            assert all(phases[s] == port_phases[p+1] for p, s in enumerate(outputs))
            colours = [digit(4, functions["witnessCode"][row], v) for v in range(97)]
            required = [digit(5, functions["requiredCode"][row], v) for v in range(97)]
            assert all(colours[a] != colours[b] for a, b in edges)
            assert all(r == 4 or colours[v] == r for v, r in enumerate(required))
            for v, (x, y) in enumerate(vertices):
                if sectors[v] < 3:
                    assert colours[v] == required[v] == palettes[sectors[v]][(x+2*y) % 3]
            for p, s in enumerate([state] + outputs):
                base = palettes[sectors[ports[p][6 if p == 0 else 0]]]
                for j, v in enumerate(ports[p]):
                    x, y = ((sigma-2) % 3, 6-j) if p == 0 else (2, j)
                    colour = patterns[s][7*x+y]
                    expected = 3 if colour == 3 else base[(sigma-colour) % 3 if p == 0 else colour]
                    assert colours[v] == required[v] == expected
            checked += 1
    assert checked == 234
    return dict(status="exact solver-free replay passed", vertices=97, edges=249,
                strip_states=13, boundary_contexts=108, complete_witnesses=checked,
                arbitrary_strip_length="proved by the Lean periodic-strip theorem",
                universal_spherical_supply="open", classical_dependencies_removed=0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=Path("lean/fourcolor-classical/MettapediaFourColor"))
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = check(args.source)
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
