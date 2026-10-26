#!/usr/bin/env python3
"""Replay original RSST presentations with precisely scoped constructor probes.

RSST sources are supplied separately for scholarly research; they are never
included in this repository. Original mathematics: Robertson, Sanders,
Seymour and Thomas; formal reference: Gonthier/Werner and Chris Emery.

The replay is program evidence, not a new Lean coverage theorem. It preserves
the original lower-degree branches for configuration fits. Direct exclusion
uses complete fixed wheel stars or the proved diamond face-length patterns.
"""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

if not __debug__:
    raise SystemExit("Run without Python optimization: assertions validate the replay.")

HERE = Path(__file__).resolve().parent
PINS = {
    "discharge.c": "b2e16d710b66b54ef193615f3901636c8361a820b01e2ef7e37d4331318aba19",
    "rules": "4a511a1df9392a7af6253bfcf4dab9bf96ea9a080465abd0b12b57788a6c3dee",
    "unavoidable.conf": "1c92fc280a9b384f736b94077fc59aac75e3d830d441ffd2d18683ee4b524e84",
    "present7": "6eb6da6355a5ba05611641b05f6a2929476ced3b4721d79d085119db29c6a257",
    "present8": "376c6c4d3b1c7530da6fd5630aca50731e554d471695e2a21e68a0d3399ee944",
    "present9": "8fe088094ac6cc993357458451d8c64f4ca4a658b8ed9f9bb26ca20127eb0034",
    "present10": "e8397f655d0b3fcf9b18fd34d28b4badc9cd0fd0e94e42f410cd2498640a84f7",
    "present11": "f3cbfcdee6e83d3087d496cb80883fe2e752a55bfc68eecaeb2bc892477f4e83",
}
BASELINE_COUNTS = {7: 49602, 8: 77304, 9: 51143, 10: 10786, 11: 1312}
DIAMONDS = {1, 2, 3, 4}
STRIPS = {4, 7, 13, 17}
LEAN = HERE.parents[2] / "lean/fourcolor-classical/MettapediaFourColor"
GEOMETRY = HERE.parents[2] / "lean/mettapedia/Mettapedia/GraphTheory/FourColor"
GEOMETRY_SOURCES = ["PentagonalDiamondGeometry.lean", "MixedDiamondGeometry.lean", "JointDiamondGeometry.lean"]
PROOF_SOURCES = [
    "ReferenceEvenWheelExclusion.lean", "ReferenceRotationMinimal.lean",
    "DiamondFamilyReducibility.lean", "DiamondProfileReducibility.lean",
    "TwoDiamondSplitRepair.lean", "PentagonalDiamondFaceReduction.lean",
    "MixedDiamondFaceReduction.lean", "JointDiamondFaceClearance.lean",
    "ThetaWheelOccurrence.lean", "ThetaWheelJointRepair.lean", "AnnularCollarRepair.lean",
]


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def patch(source):
    source = source.replace("/* function prototypes */", "#include <string.h>\n\n/* function prototypes */", 1)
    anchor = "#endif\n\n/**************************************************************************"
    assert source.count(anchor) == 1
    source = source.replace(anchor, '#endif\n#include "constructor_closure_oracle.h"\n\n/**************************************************************************', 1)
    anchor = "   int h, i, j, v, redring, redverts;"
    assert source.count(anchor) == 1
    source = source.replace(anchor, anchor + "\n   int fo_first = 1;", 1)
    pattern = r"      for \(h = 0; h < noconf; \+\+h\)\s+if \(SubConf\(adjmat, B->upp, redquestions\[h\], edgelist, image\)\)\s+break;"
    source, count = re.subn(pattern, """      h = fo_select(B, adjmat, edgelist, redquestions, conf,
                    image, noconf, lineno, fo_first);
      fo_first = 0;
      if (h == -2 || h == -3) continue;""", source)
    assert count == 1
    return source


SELFTEST = r'''
static void fixture(tp_axle *A, int n, int mask)
{
    int i;
    for (i = 0; i < CARTVERT; ++i) { A->low[i] = 5; A->upp[i] = 12; }
    A->low[0] = A->upp[0] = n;
    for (i = 1; i <= n; ++i)
        A->low[i] = A->upp[i] = (mask & (1 << (i-1))) ? 5 : 6;
}
int main(void)
{
    tp_axle A;
    tp_adjmat adj;
    int n, mask, h, degree, pairs, ring, ok, i;
    for (n = 6; n <= 10; ++n) for (mask = 0; mask < (1 << n); ++mask) {
        fixture(&A,n,mask);
        fo_trusted_adjacency(&A,adj);
        h = -1; degree = pairs = ring = 0;
        ok = fo_wheel(&A,adj,&h,&degree,&pairs,&ring);
        printf("W %d %d %d %d %d %d %d\n",n,mask,ok,h,degree,pairs,ring);
    }
    /* A degree upper bound is not an exact profile. */
    fixture(&A,8,0); A.low[1] = 5;
    fo_trusted_adjacency(&A,adj);
    if (fo_wheel(&A,adj,&h,&degree,&pairs,&ring)) return 71;
    fixture(&A,8,0); A.upp[1] = 12;
    fo_trusted_adjacency(&A,adj);
    if (fo_wheel(&A,adj,&h,&degree,&pairs,&ring)) return 72;
    /* Upper=5 draws the hat-hat edge only for a genuinely fixed spoke. */
    fixture(&A,8,1); fo_trusted_adjacency(&A,adj);
    if (adj[16][9] != 1) return 73;
    A.upp[1] = 6; fo_trusted_adjacency(&A,adj);
    if (adj[16][9] >= 0 || adj[9][16] >= 0) return 74;
    for (i = 0; i < CARTVERT; ++i) if (adj[16][i] == 1 || adj[i][9] == 1)
        return 75;
    printf("CONTROLS 5\n");
    return 0;
}
'''


def independent_pairing(n, mask):
    if n % 2:
        return False
    remaining = {i for i in range(n) if mask & (1 << i)}

    def cover(vertices):
        if not vertices:
            return True
        i = min(vertices)
        return any(j in vertices and cover(vertices - {i, j})
                   for j in ((i-1) % n, (i+1) % n))

    return cover(remaining)


def controls(source, output):
    path = output / "oracle_controls.c"
    path.write_text(source.replace("main(ac, av)", "reference_main(ac, av)", 1) + SELFTEST)
    executable = output / "oracle_controls"
    subprocess.run(["gcc", "-O1", "-std=gnu89", "-w", "-fsanitize=address,undefined",
                    "-I", str(HERE), str(path), "-o", str(executable)], check=True,
                   stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    process = subprocess.run([str(executable.resolve())], check=True, capture_output=True, text=True, timeout=60)
    count = 0
    for line in process.stdout.splitlines():
        if line.startswith("W "):
            n, mask, ok, hub, degree, pairs, ring = map(int, line.split()[1:])
            assert bool(ok) == independent_pairing(n, mask), (n, mask, ok)
            if ok:
                assert hub == 0 and degree == n and pairs == mask.bit_count() // 2
                assert ring == 2 * (n-pairs)
            count += 1
    assert count == sum(2**n for n in range(6, 11))
    assert "CONTROLS 5" in process.stdout
    (output / "oracle-controls.txt").write_text(process.stdout)
    return dict(cyclic_words=count, extra_guards=5, independent_pairing_agrees=True,
                address_and_undefined_sanitizers_pass=True)


def availability():
    return dict(
        matched_even_wheel=dict(status="ADMITTED", minimum_counterexample_domain="reference",
            theorem="FourColor.ReferenceEvenWheelExclusion.exclude",
            hypotheses="Fixed complete cyclic star; even hub 6,8,10; petal degrees 5/6; fives tile into disjoint adjacent pairs.",
            ring="2*(hub_degree-number_of_pairs); main replay <=14; auxiliary replay admits the full native theorem."),
        diamond_configuration_family=dict(status="ADMITTED_WITH_LOWER_DEGREE_BRANCHES",
            configurations=[1,2,3,4], inherited_original_base=[6],
            theorem="FourColor.DiamondFamilyReducibility.configuration1 through configuration4",
            hypotheses="Exact RSST upper-degree configuration fit, checked by CheckIso; every original lower-degree stack branch remains."),
        face_diamonds=dict(status="ADMITTED", hypotheses=[
            "Degree-five center and three consecutive degree-five neighbors.",
            "Degree-five center with consecutive neighbor degrees 5,6,5.",
            "Degree-six endpoints with degree-five opposite vertices in both incident triangles."],
            geometry="Reference minimality supplies graph-backed vertex minimality and internal connectivity. JointDiamondFaceClearance derives the formerly explicit BoundaryClear guard."),
        theta=dict(status="NOT_ADMITTED", theorem="FourColor.ThetaWheelJointRepair.reconstruct",
            missing="A complete Data occurrence, including independent rigid vertices and actual exterior geometry.",
            probe="Complete known active stars only. In their induced wheel the only theta has four vertices. All such candidates have a forced rigid-rigid edge.",
            scope="Does not exclude recognition using partially known active stars, additional geometric theorems, or other quotient choices."),
        collars_and_tubes=dict(status="NOT_ADMITTED",
            missing="Actual annular embeddings, ordered shores, complete slab rotations and seam hypotheses are not supplied by the current axle adapter.",
            distinction="The checked 16-column collar and the width-five multirow tube are not the capped path-square configurations."),
        capped_path_square_strips=dict(status="UNIFORM_REPAIR_OPEN", configurations=[4,7,13,17],
            admitted_configuration=[4], geometry_receipt="capped-triangle-strip-audit.json",
            missing="A repair-preserving end-extension theorem. Exact adjacency and boundary isomorphisms alone are not reducibility."))


def rows(path):
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt") as stream:
        for line in stream:
            parts = line.rstrip("\n").split("\t")
            assert len(parts) == 14
            event, call, source_line, top, hub, degree, pairs, ring, chosen = map(int, parts[:9])
            faces, theta_candidates, theta_blocked = map(int, parts[9:12])
            hits = tuple(map(int, parts[12].split(","))) if parts[12] else ()
            ranges = tuple(tuple(map(int, part.split(":"))) for part in parts[13].split(","))
            yield dict(event=event, call=call, line=source_line, top=top,
                       wheel_hub=hub, wheel_degree=degree, wheel_pairs=pairs,
                       wheel_ring=ring, chosen=chosen, face_diamonds=faces,
                       theta_candidates=theta_candidates, theta_blocked=theta_blocked,
                       hits=hits, ranges=ranges)


def summarize(path, ready):
    count = top = wheel = wheel_wide = diamond = union = direct = direct_diamond = 0
    theta_candidates = theta_blocked = 0
    face_counts = Counter()
    original = Counter()
    hit_frequency = Counter()
    strip_hits = Counter()
    chosen_family = Counter()
    residual_profiles = Counter()
    residual_examples = []
    wheel_profiles = Counter()
    per_family = Counter()
    for r in rows(path):
        count += 1
        assert r["event"] == count
        assert r["chosen"] != -1, "Unclosed axle in a supposedly successful replay"
        top += r["top"]
        bounded_wheel = r["wheel_hub"] >= 0 and r["wheel_ring"] <= 14
        is_wheel = bounded_wheel or (r["wheel_hub"] >= 0 and ready == "ready-wide")
        is_diamond = bool(DIAMONDS.intersection(r["hits"])) or r["face_diamonds"] != 0
        wheel += bounded_wheel
        wheel_wide += r["wheel_hub"] >= 0 and r["wheel_ring"] > 14
        diamond += is_diamond
        union += is_wheel or is_diamond
        hit_frequency.update(r["hits"])
        strip_hits.update(STRIPS.intersection(r["hits"]))
        per_family.update(DIAMONDS.intersection(r["hits"]))
        theta_candidates += r["theta_candidates"]
        theta_blocked += r["theta_blocked"]
        face_counts.update(bit for bit in (1, 2, 4) if r["face_diamonds"] & bit)
        if r["wheel_hub"] >= 0:
            wheel_profiles[f'{r["wheel_degree"]}/{r["wheel_pairs"]}/{r["wheel_ring"]}'] += 1
        if r["chosen"] == -2:
            direct += 1
        elif r["chosen"] == -3:
            direct_diamond += 1
        elif ready and r["chosen"] in DIAMONDS:
            chosen_family[r["chosen"]] += 1
        else:
            original[r["chosen"]] += 1
        if not (is_wheel or is_diamond):
            word = canonical_spokes(r["ranges"])
            residual_profiles[word] += 1
            if len(residual_examples) < 6:
                residual_examples.append({k: r[k] for k in ("event", "call", "line", "hits", "ranges")})
    return dict(stack_visits=count, top_level_reduce_calls=top,
                fixed_wheel_ring_at_most_14=wheel, fixed_wheel_larger_ring=wheel_wide,
                wheel_profiles=dict(sorted(wheel_profiles.items())),
                diamond_upper_fits=diamond, diamond_upper_fits_by_configuration=dict(sorted(per_family.items())),
                family_fit_union=union, residual_fit_visits=count-union,
                direct_wheel_closures=direct, chosen_family_semireductions=dict(sorted(chosen_family.items())),
                direct_face_diamond_closures=direct_diamond, face_diamond_fixed_fits=dict(sorted(face_counts.items())),
                smallest_theta_candidates=theta_candidates, smallest_theta_mandatory_rigid_edge=theta_blocked,
                original_configurations_used=sorted(original), original_configuration_uses=dict(sorted(original.items())),
                all_configuration_hit_frequency=dict(sorted(hit_frequency.items())),
                unproved_strip_potential_fits=dict(sorted(strip_hits.items())),
                residual_spoke_profiles=residual_profiles.most_common(15),
                residual_examples=residual_examples)


def canonical_spokes(ranges):
    d = ranges[0][0]
    word = tuple(ranges[1:d+1])
    orbit = [w[i:]+w[:i] for w in (word, word[::-1]) for i in range(d)]
    return ",".join(str(a) if a == b else f"{a}-{b}" for a, b in min(orbit))


def run_one(executable, rsst, output, mode, degree, allowed=None):
    work = output / mode / f"p{degree}"
    work.mkdir(parents=True, exist_ok=True)
    for name in ("rules", "unavoidable.conf", f"present{degree}"):
        target = work / name
        if not target.exists():
            target.symlink_to((rsst / name).resolve())
    trace = work / "axles.tsv"
    env = dict(os.environ, CONSTRUCTOR_MODE="ready-wide" if mode == "ready-wide" else ("ready" if mode != "baseline" else "baseline"),
               CONSTRUCTOR_TRACE=str(trace.resolve()))
    if allowed is not None:
        env["CONSTRUCTOR_ALLOWED"] = str(allowed.resolve())
    else:
        env.pop("CONSTRUCTOR_ALLOWED", None)
    started = time.monotonic()
    with (work / "out.txt").open("w") as stdout, (work / "err.txt").open("w") as stderr:
        process = subprocess.run([str(executable.resolve()), f"present{degree}"], cwd=work, env=env,
                                 stdout=stdout, stderr=stderr, timeout=900)
    seconds = time.monotonic() - started
    text = (work / "out.txt").read_text()
    # RSST Error exits with a line number; status zero alone is NOT success.
    assert process.returncode == 0 and f"present{degree} verified." in text, (mode, degree, process.returncode)
    report = summarize(trace, mode if mode != "baseline" else False)
    if mode == "baseline":
        assert report["stack_visits"] == BASELINE_COUNTS[degree], (degree, report["stack_visits"])
    report.update(degree=degree, mode=mode, wall_seconds=round(seconds, 6),
                  trace_sha256=digest(trace), output_sha256=digest(work / "out.txt"),
                  verified_marker=True)
    compressed = trace.with_suffix(".tsv.gz")
    with trace.open("rb") as src, gzip.GzipFile(filename="", mode="wb", fileobj=compressed.open("wb"), mtime=0) as dest:
        shutil.copyfileobj(src, dest)
    trace.unlink()
    (work / "summary.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({k: report[k] for k in ("mode", "degree", "stack_visits", "family_fit_union", "direct_wheel_closures", "wall_seconds")}), flush=True)
    return report


def family_fit(r, wide=False):
    return bool(r["face_diamonds"] or DIAMONDS.intersection(r["hits"]) or
                (r["wheel_hub"] >= 0 and (wide or r["wheel_ring"] <= 14)))


def baseline_frontier(output):
    """Retain event-level evidence privately; publish compact aggregate counts."""
    frequency = Counter()
    chosen = Counter()
    strip_union = set()
    fan_union = set()
    strip_chosen = Counter()
    forced = {}
    forced_wide = {}
    degree_rows = []
    example = None
    residual_count = 0
    theta_candidates = theta_blocked = 0
    proof_calls = {}
    for degree in range(7, 12):
        counts = Counter()
        for r in rows(output / f"baseline/p{degree}/axles.tsv.gz"):
            counts["baseline_stack_visits"] += 1
            counts["family_upper_fits_or_direct_closures"] += family_fit(r)
            counts["native_wheel_fits_ring_at_most_14"] += r["wheel_hub"] >= 0 and r["wheel_ring"] <= 14
            counts["native_wheel_fits_any_ring"] += r["wheel_hub"] >= 0
            counts["face_diamond_direct_fits"] += r["face_diamonds"] != 0
            theta_candidates += r["theta_candidates"]
            theta_blocked += r["theta_blocked"]
            if not family_fit(r):
                residual_count += 1
                frequency.update(r["hits"])
                chosen[r["chosen"]] += 1
                strip_chosen.update(STRIPS.intersection(r["hits"]))
                if STRIPS.intersection(r["hits"]):
                    strip_union.add((degree, r["event"]))
                if {24,26}.intersection(r["hits"]):
                    fan_union.add((degree,r["event"]))
                if r["top"] and len(r["hits"]) == 1:
                    witness = dict(degree=degree, event=r["event"], call=r["call"],
                                   line=r["line"], ranges=r["ranges"], only_configuration=r["hits"][0])
                    forced.setdefault(r["hits"][0], witness)
                    if not family_fit(r, wide=True):
                        forced_wide.setdefault(r["hits"][0], witness)
                if example is None:
                    example = dict(degree=degree, **{k:r[k] for k in ("event", "line", "hits", "ranges")})
        counts["residual_stack_visits"] = counts["baseline_stack_visits"] - counts["family_upper_fits_or_direct_closures"]
        degree_rows.append(dict(degree=degree, **counts))
    for mode in ("ready", "ready-wide"):
        counts = Counter()
        originals = set()
        forced_in_replay = set()
        call_success = {}
        for degree in range(7, 12):
            for r in rows(output / mode / f"p{degree}/axles.tsv.gz"):
                counts["stack_visits"] += 1
                counts["direct_wheel_closures"] += r["chosen"] == -2
                counts["direct_face_diamond_closures"] += r["chosen"] == -3
                counts["diamond_semireductions"] += r["chosen"] in DIAMONDS
                is_original = r["chosen"] > 4
                counts["residual_stack_visits"] += is_original
                if is_original:
                    originals.add(r["chosen"])
                key = degree, r["call"]
                call_success[key] = call_success.get(key, True) and not is_original
                if r["top"] and is_original and len(r["hits"]) == 1:
                    forced_in_replay.add(r["chosen"])
        assert originals == set(forced_in_replay) == set(forced)
        counts["top_level_reduce_calls"] = len(call_success)
        counts["top_level_calls_closed_entirely_by_families"] = sum(call_success.values())
        proof_calls[mode] = dict(**counts, original_certificates_used=len(originals),
                                 original_configuration_ordinals=sorted(originals))
    assert sum(r["baseline_stack_visits"] for r in degree_rows) == 190147
    assert set(forced) == set(forced_wide) == set(range(5,634)) - {8,12,19,21}
    assert len(forced) == 625
    (output / "forced-singleton-witnesses.json").write_text(json.dumps(forced, indent=2)+"\n")
    # A short residual is a proof-relevant negative control: family closure
    # cannot silently bypass a uniquely required configuration.
    return dict(by_degree=degree_rows, replay=proof_calls,
                smallest_complete_star_theta_candidates=theta_candidates,
                smallest_theta_candidates_with_forced_rigid_edge=theta_blocked,
                forced_singleton_top_level_inputs=len(forced),
                forced_singletons_survive_larger_wheel_rings=len(forced_wide),
                forced_singleton_file_sha256=digest(output / "forced-singleton-witnesses.json"),
                residual_original_first_choices=chosen.most_common(12),
                residual_catalogue_fit_frequency=frequency.most_common(12),
                R024_R026_residual_upper_fit_union=len(fan_union),
                unproved_strips=dict(residual_upper_fit_union=len(strip_union),
                                     per_configuration_upper_fits=dict(sorted(strip_chosen.items())),
                                     admitted_as_oracle=False),
                first_residual=example)


def verify_restricted(executable, rsst, output, frontier):
    allowed = output / "retained-configurations.txt"
    ids = frontier["replay"]["ready"]["original_configuration_ordinals"]
    allowed.write_text("\n".join(map(str, ids))+"\n")
    # This physically disables all other catalogue slots except the four
    # proved diamond slots, which remain family semireduction inputs.
    reports = [run_one(executable, rsst, output, "restricted", d, allowed) for d in range(7, 12)]
    for report in reports:
        original = json.loads((output / f'ready/p{report["degree"]}/summary.json').read_text())
        assert report["trace_sha256"] == original["trace_sha256"]
    # Remove the sole closer of the first residual. The original C program
    # must reject, even though the family oracles remain enabled.
    missing = output / "retained-without-R024.txt"
    missing.write_text("\n".join(str(i) for i in ids if i != 24)+"\n")
    work = output / "negative-control"
    work.mkdir(exist_ok=True)
    for name in ("rules", "unavoidable.conf", "present7"):
        if not (work/name).exists():
            (work/name).symlink_to((rsst/name).resolve())
    env = dict(os.environ, CONSTRUCTOR_MODE="ready", CONSTRUCTOR_TRACE=str((work/"axles.tsv").resolve()),
               CONSTRUCTOR_ALLOWED=str(missing.resolve()))
    process = subprocess.run([str(executable.resolve()), "present7"], cwd=work, env=env,
                             capture_output=True, text=True, timeout=60)
    rejected = list(rows(work/"axles.tsv"))
    assert "present7 verified." not in process.stdout and process.returncode != 0
    assert rejected and rejected[-1]["chosen"] == -1 and rejected[-1]["hits"] == (24,)
    (work/"out.txt").write_text(process.stdout+process.stderr)
    return dict(all_five_restricted_replays_pass=True, traces_identical=True,
                removal_of_R024_rejected=True, rejection_exit_status=process.returncode)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rsst", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--degrees", type=int, nargs="+", default=list(range(7, 12)))
    parser.add_argument("--modes", nargs="+", default=["baseline", "ready", "ready-wide"], choices=["baseline", "ready", "ready-wide"])
    parser.add_argument("--receipt", type=Path, help="Write a compact, publishable receipt (no source copies or host paths).")
    args = parser.parse_args()
    for name, expected in PINS.items():
        assert digest(args.rsst / name) == expected, f"Unpinned RSST input: {name}"
    args.output.mkdir(parents=True, exist_ok=True)
    patched = args.output / "discharge_constructor.c"
    patched.write_text(patch((args.rsst / "discharge.c").read_text()))
    checks = controls(patched.read_text(), args.output)
    header = HERE / "constructor_closure_oracle.h"
    executable = args.output / "discharge_constructor"
    subprocess.run(["gcc", "-O2", "-std=gnu89", "-Wno-implicit-int", "-Wno-implicit-function-declaration",
                    "-I", str(HERE), str(patched), "-o", str(executable)], check=True,
                   stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    reports = [run_one(executable, args.rsst, args.output, mode, degree)
               for mode in args.modes for degree in args.degrees]
    receipt = dict(schema=1, evidence="PROGRAM_REPLAY_NOT_LEAN_COVERAGE", controls=checks,
                   source_pins=PINS, instrumentation_sha256={p.name:digest(p) for p in (Path(__file__),header)},
                   baseline=dict(coverage_entries=633, original_certificates=628, rules=32),
                   availability=availability(),
                   proof_source_sha256={p:digest(LEAN/p) for p in PROOF_SOURCES},
                   geometry_source_sha256={p:digest(GEOMETRY/p) for p in GEOMETRY_SOURCES},
                   interpretation=dict(axles="Reduce-stack visits, including repeated and choice-dependent lower-degree obligations; not fully specified realizable maps.",
                       semireducibility="An upper-degree family fit need not close the entire limited part; lower-degree branches are retained.",
                       original_certificates_removed_by_this_measurement=0,
                       previously_replaced_original_certificates=[1,2,3,4,19],
                       new_lean_oracle_or_coverage_theorem=False,
                       rules_changed=False),
                   reports=reports)
    if args.degrees == list(range(7,12)) and set(args.modes) == {"baseline","ready","ready-wide"}:
        receipt["frontier"] = baseline_frontier(args.output)
        receipt["restricted_replay"] = verify_restricted(executable, args.rsst, args.output, receipt["frontier"])
    (args.output / "measurement.json").write_text(json.dumps(receipt, indent=2)+"\n")
    if args.receipt:
        public = {k:v for k,v in receipt.items() if k != "reports"}
        public["traces"] = [{k:r[k] for k in ("degree","mode","trace_sha256","output_sha256","verified_marker")}
                            for r in reports]
        args.receipt.write_text(json.dumps(public, indent=2)+"\n")


if __name__ == "__main__":
    main()
