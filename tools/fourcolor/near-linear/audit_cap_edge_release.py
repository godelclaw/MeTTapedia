#!/usr/bin/env python3
"""Replay the geometric cap-edge repair on the existing triangulated sphere.

Lean proves the strip's colour forcing, component isolation and actual-map
reconstruction for arbitrary exteriors under explicit hypotheses. This
program checks the decoded source, fixture correspondence and all exterior
colourings of its three fixed inputs. It stores no colouring or move table.
"""
import argparse
import ast
from hashlib import sha256
import json
from pathlib import Path
import re

from audit_boundary_observation import proper, switch
from audit_diamond_sources import require
from audit_five_triangle_collapse import graph
from audit_strip_fan_repair import code, domain


def literal(text, name):
    row = re.search(rf'^def {name}\b[^\n]* := !(.+)$', text, re.M)
    require(row is not None, 'Missing literal: ' + name)
    return ast.literal_eval(row[1])


def colour_array(text, name):
    row = re.search(rf'^def {name}\b[^\n]* := !\[([^]]+)\]', text, re.M)
    require(row is not None, 'Missing colour array: ' + name)
    return list(map(int, re.findall(r'\bc([0-3])\b', row[1])))


def colourings(adj, boundary):
    colours = list(boundary) + [-1] * (len(adj) - len(boundary))
    def visit():
        options = [(v, set(range(4)) - {colours[w] for w in ns if colours[w] >= 0})
                   for v, ns in enumerate(adj) if colours[v] < 0]
        if not options:
            yield tuple(colours)
            return
        v, choices = min(options, key=lambda row: (len(row[1]), -len(adj[row[0]]), row[0]))
        for colour in sorted(choices):
            colours[v] = colour
            yield from visit()
            colours[v] = -1
    yield from visit()


def verify(here):
    root = here.parents[2]
    package = root / 'lean/fourcolor-classical/MettapediaFourColor'
    fixture = package / 'StripSixPhaseExample.lean'
    text = fixture.read_text()
    ambient = [set(s) for s in literal(text, 'star')]
    exterior = [set(s) for s in literal(text, 'neighbours')]
    require(len(ambient) == 39 and len(exterior) == 31, 'Changed fixture carriers')
    require(all(ns == ambient[v] & set(range(31)) for v, ns in enumerate(exterior)),
            'Exterior is not the induced complement')
    require(min(map(len, ambient)) == 5 and len(exterior[0]) == 4 and len(exterior[1]) == 3,
            'Changed geometric degrees')
    source = here / 'D0099.conf'
    ring, patch = graph(source.read_bytes())
    require(ring == 11 and len(patch) == 19, 'Changed source carrier')
    image = lambda v: v if v < ring else v + 20
    require(all(ambient[image(v)] == {image(w) for w in patch[v]} for v in range(ring, 19)),
            'The core stars are incomplete')
    require(all(image(w) in ambient[image(v)] for v, ns in enumerate(patch) for w in ns),
            'Source embedding loses an edge')
    law = (package / 'StripCapEdgeRelease.lean').read_text()
    consumer = (package / 'StripCapEdgeExample.lean').read_text()
    points = literal(consumer, 'shellPoint')
    edges = ast.literal_eval(re.search(r'def edges\b[^:]*:.*?:=\s*(\[.*?\])', law, re.S)[1])
    attachment_row = re.search(r'^def attachments\b[^\n]*\n\s*!(.+)$', law, re.M)
    require(attachment_row is not None, 'Missing strip attachments')
    attachments = ast.literal_eval(attachment_row[1])
    require(len(points) == 10 and len(edges) == 16 and sum(map(len, attachments)) == 13,
            'Changed strip interface')
    require(all(points[b] in exterior[points[a]] for a, b in edges), 'Strip internal edge absent')
    require(all(j in exterior[points[i]] for i, row in enumerate(attachments) for j in row),
            'Strip boundary edge absent')
    left_text = law.split('def left', 1)[1].split('def boundary', 1)[0]
    lefts = [list(map(int, re.findall(r'\bc([0-3])\b', row)))
             for row in re.findall(r'!\[([^]]+)\]', left_text)]
    require(lefts == [[1, 0, 3], [1, 3, 0], [3, 0, 3]], 'Changed cap parameter')
    core = colour_array(law, 'coreColour')
    require(len(core) == 8, 'Changed common source witness')
    _, indices = domain(ring)
    records = []
    adjacency = dict(enumerate(exterior))
    for l, left in enumerate(lefts):
        word = [0, 1, 3, 2, 0, *left, 2, 3, 2]
        trace = tuple(a ^ b for a, b in zip(word, word[1:] + word[:1]))
        count = 0
        for initial in colourings(exterior, word):
            count += 1
            initial = dict(enumerate(initial))
            proper(adjacency, initial)
            require(initial[points[9]] == 3, 'The strip colour is not forced')
            answer, support = switch(adjacency, initial, (0, 1), 0)
            require(support == {0, 1}, 'The cap edge is not an isolated component')
            repaired = [1, 0, 3, 2, 0, *left, 2, 3, 2]
            require([answer[v] for v in range(ring)] == repaired, 'Changed repaired boundary')
            patch_colours = repaired + core
            proper(dict(enumerate(patch)), dict(enumerate(patch_colours)))
            whole = answer | {image(v): patch_colours[v] for v in range(ring, 19)}
            proper(dict(enumerate(ambient)), whole)
        require(count > 0, 'Vacuous input on the fixture')
        records.append({'input_index': l, 'boundary_class': indices[code(trace)],
                        'exterior_colourings_exhaustively_checked': count,
                        'physical_switches': 1, 'whole_source_and_ambient_reconstruction': True})
    require([r['boundary_class'] for r in records] == [3047, 3114, 3533],
            'The canonical inputs no longer correspond to the three R3 classes')
    return {'classification': 'INDEPENDENT_PROGRAM_REPLAY',
            'source_sha256': sha256(source.read_bytes()).hexdigest(),
            'fixture': str(fixture.relative_to(root)), 'fixture_sha256': sha256(fixture.read_bytes()).hexdigest(),
            'verifier_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
            'ambient_vertices': 39, 'exterior_vertices': 31,
            'ambient_degree_range': [min(map(len, ambient)), max(map(len, ambient))],
            'strip_internal_vertices': 10, 'strip_internal_edges': len(edges),
            'strip_boundary_attachments': sum(map(len, attachments)),
            'shared_core_assignment': core, 'records': records,
            'scope': 'All fixed-input colourings of one existing sphere. The Lean law is uniform over arbitrary exteriors with the explicit strip, degree and input hypotheses. No automatic replacement input, independent coverage supply or catalogue reduction is established.'}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    report = verify(Path(__file__).resolve().parent)
    payload = json.dumps(report, indent=2) + '\n'
    if args.output:
        args.output.write_text(payload)
    print(payload, end='')
