#!/usr/bin/env python3
"""Replay capped triangle strips with the pinned RSST D-closure.

Original mathematics and research software: Robertson, Sanders, Seymour and
Thomas. Sources must be obtained separately; they are not redistributed here.
The generator is independent of the checker. Results are program evidence,
not a uniform reducibility theorem or a certificate-removal audit.
"""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re
import subprocess
import time

from audit_capped_triangle_strip import geometry, verify_rotations

SOURCE_HASH = "f49caf1bffe3721f2c45c9fadcf13f45f058a4c744d858ed35d6c2bf6872ec77"


def admissible(turns):
    """Every vertex of the core boundary needs an exterior neighbour."""
    return "LLL" not in turns and "RRR" not in turns


def proper_orbits(ring):
    """Proper four-colourings of the cycle, modulo a shared palette change.

    Equivalently, nonzero Klein-four edge words summing to zero, modulo the
    six permutations of the nonzero colours. The even case includes the
    monochromatic edge-word orbits, whose stabilizers are nontrivial.
    """
    return (3 ** ring + (15 if ring % 2 == 0 else -3)) // 24


def configuration(turns):
    graph = geometry(turns)
    verify_rotations(graph)
    ring = len(graph["ring"])
    count = len(graph["adjacency"])
    triangles = len(turns) + 2
    assert ring == triangles + 6 and count == 2 * triangles + 8
    core = set(graph["core"])
    assert all(len(graph["adjacency"][v] & core) < len(graph["adjacency"][v])
               for v in core)
    first = graph["stars"][0]
    shift = first.index(1)
    reverse = first[shift - 1] != ring - 1
    rows = []
    for vertex in range(count):
        neighbors = graph["stars"][vertex]
        if reverse:
            neighbors = neighbors[::-1]
        if vertex < ring:
            shift = neighbors.index((vertex + 1) % ring)
            neighbors = neighbors[shift:] + neighbors[:shift]
            assert neighbors[-1] == (vertex - 1) % ring
        rows.append(f"{vertex + 1} {len(neighbors)} " +
                    " ".join(str(v + 1) for v in neighbors))
    name = f"strip_t{triangles}_{turns or '-'}"
    coordinates = [" ".join("0" for _ in range(min(8, count - start)))
                   for start in range(0, count, 8)]
    text = [name, f"{count} {ring} 0 0", "0", *rows, *coordinates]
    return dict(name=name, triangles=triangles, turns=turns, ring=ring,
                vertices=count), "\n".join(text) + "\n"


def prepare_checker(source):
    """Keep both D-closure routines unchanged; omit unrelated assertions."""
    assert source.count("      checkcontract(live, nlive, diffangle, sameangle, contract, power);") == 1
    source = source.replace(
        "      checkcontract(live, nlive, diffangle, sameangle, contract, power);",
        '      (void) printf("FINAL_NLIVE %ld\\n", nlive);')
    old = ('      (void) printf("\\n   *** ERROR: DISCREPANCY IN NUMBER OF '
           'EXTENDING COLOURINGS ***\\n");\n      exit(31);')
    assert source.count(old) == 1
    return source.replace(old, '      (void) printf("\\n   Extent computed independently.\\n");')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True,
                        help="Separately obtained original RSST reduce.c")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--max-triangles", type=int, default=8,
                        help="2 through 8; the original checker supports rings at most 14")
    args = parser.parse_args()
    if not 2 <= args.max_triangles <= 8:
        parser.error("the pinned checker's ring bound requires 2 <= max-triangles <= 8")
    source = args.source.read_bytes()
    if sha256(source).hexdigest() != SOURCE_HASH:
        raise SystemExit("RSST source differs from the audited pin")
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    records, blocks = [], []
    for triangles in range(2, args.max_triangles + 1):
        for letters in product("LR", repeat=triangles - 2):
            turns = "".join(letters)
            if not admissible(turns):
                continue
            record, text = configuration(turns)
            records.append(record)
            blocks.append(text)
    data = "\n".join(blocks) + "\n\n"
    (output / "strips.conf").write_text(data)
    (output / "reduce_d_only.c").write_text(prepare_checker(source.decode()))
    subprocess.run(["gcc", "-O2", "-std=gnu89", "-w", "-o", "reduce_d_only",
                    "reduce_d_only.c"], cwd=output, check=True,
                   capture_output=True, text=True)
    start = time.monotonic()
    result = subprocess.run([str(output / "reduce_d_only"), "strips.conf"],
                            cwd=output, capture_output=True, text=True)
    seconds = time.monotonic() - start
    (output / "reduce-output.txt").write_text(result.stdout + result.stderr)
    result.check_returncode()
    parsed = list(re.finditer(r"This has ring-size (\d+).*?FINAL_NLIVE (\d+)",
                              result.stdout, re.S))
    if len(parsed) != len(records):
        raise SystemExit("Checker output does not account for every generated configuration")
    controls = {"strip_t2_-": (81, 154), "strip_t3_L": (211, 0),
                "strip_t4_LR": (536, 0), "strip_t5_LRL": (1363, 0)}
    for record, match in zip(records, parsed):
        ring, residual = map(int, match.groups())
        assert ring == record["ring"]
        block = match.group()
        extent = int(re.search(r"There are (\d+) colourings that extend", block)[1])
        table = block.split("signed matchings\n", 1)[1].split("***", 1)[0]
        raw_levels = [int(line.split()[0]) for line in table.splitlines() if line.strip()]
        assert raw_levels[0] == (3 ** (ring - 1) + 1) // 2 - extent
        physical_levels = [proper_orbits(ring) - extent, *raw_levels[1:]]
        assert physical_levels[-1] == residual
        if record["name"] in controls:
            assert (extent, residual) == controls[record["name"]]
        record.update(extending_orbits=extent, remaining=residual,
                      proper_boundary_orbits=proper_orbits(ring),
                      raw_code_levels=raw_levels, proper_domain_levels=physical_levels)
    report = dict(status="PROGRAM_EVIDENCE_ONLY", source_sha256=SOURCE_HASH,
                  input_sha256=sha256(data.encode()).hexdigest(),
                  domain="Admissible turn words: no LLL or RRR; end degrees five, all others six.",
                  changes="Extent-claim exit and contract verification omitted; D-closure unchanged.",
                  admitted_by_triangle_count=dict(Counter(x["triangles"] for x in records)),
                  positive_members=sum(x["triangles"] >= 3 and x["remaining"] == 0 for x in records),
                  new_oracles=0, independent_certificates_removed=0,
                  checker_seconds=round(seconds, 3), configurations=records)
    (output / "results.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k != "configurations"}, indent=2))


if __name__ == "__main__":
    main()
