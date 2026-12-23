"""Print a standalone Mathlib proof, with selected axiom reports at the end."""

import argparse
from pathlib import Path


PREFIX = "Mettapedia.Combinatorics.WitnessRigidity."
BASE = Path(__file__).resolve().parents[4] / "lean/mettapedia"
TARGETS = {
    "group": ("OrbitExponent", ("Orbit.Regular.bound", "Orbit.Regular.second")),
    "slice": ("OrbitTable", ("Orbit.Regular.bound", "Orbit.Regular.second",
                             "Orbit.measured_pairs", "Orbit.ternary",
                             "Orbit.table", "Orbit.trits")),
    "universal": ("UniversalProbeStencil", (
        "UniversalProbe.flags", "UniversalProbe.frame_spans", "UniversalProbe.determine",
        "UniversalProbe.criterion", "UniversalProbe.adaptive", "UniversalProbe.value_blind",
        "UniversalProbe.measurements", "UniversalProbe.sufficient.decides_all",
        "UniversalProbe.lower", "UniversalProbe.value_lower", "UniversalProbe.differences",
        "UniversalProbe.values", "UniversalProbe.sizes")),
    "probe": ("LocalProbeSharp", ("LocalProbe.cover", "LocalProbe.density",
                                  "LocalProbe.global_iff", "LocalProbe.dichotomy",
                                  "LocalProbe.example_sep", "LocalProbe.example_density")),
    "rank": ("SignRankPairs", ("SignRank.paired_zero", "SignRank.diagonal",
                              "SignRank.faithful", "SignRank.difference_space",
                              "SignRank.classification", "SignRank.ternary")),
    "mixed": ("MixedPairs", ("Mixed.Frame.polar_zero", "Mixed.equal", "Mixed.quiet",
                              "Mixed.shorten", "Mixed.residue", "Mixed.ternary")),
    "detach": ("DetachPairs", ("Detach.model", "Detach.many", "Detach.exact_count",
                               "Detach.reduced", "Detach.counterexample", "Detach.ternary")),
    "factors": ("SumFactorPacking", ("SumFactor.reads_iff", "SumFactor.factor_iff",
                                    "SumFactor.decoder_iff", "SumFactor.covered.count",
                                    "SumFactor.maximal_iff", "SumFactor.packing")),
    "curved": ("CurvedPairs", ("Curved.matched", "Curved.line", "Curved.iff_zero",
                              "Curved.independent", "Curved.ternary")),
    "anisotropic": ("AnisotropicPairs", ("Anisotropic.exclude", "Anisotropic.criterion",
                                        "Anisotropic.equivalence", "Anisotropic.ternary")),
    "twins": ("TwinsPairs", ("Twins.table", "Twins.plane", "Twins.twins",
                            "Twins.independence", "Twins.ternary")),
    "normal": ("NormalSpacePairs", ("NormalSpace.law", "NormalSpace.square",
                                    "NormalSpace.disjoint", "NormalSpace.mixed",
                                    "NormalSpace.core_le", "NormalSpace.classify",
                                    "NormalSpace.independent_iff", "NormalSpace.range_iff",
                                    "NormalSpace.ternary")),
    "graphs": ("GraphFlatPairs", ("GraphFlat.alphabet", "GraphFlat.relation_size",
                                "GraphFlat.pairs", "GraphFlat.bound", "GraphFlat.kernel",
                                "GraphFlat.sharp", "GraphFlat.ternary")),
    "pencil": ("PencilPairs", ("Pencil.Tally.bound", "Pencil.fixed", "Pencil.bound",
                             "Pencil.units_bound", "Pencil.signs_bound", "Pencil.ternary")),
    "minimum": ("ChordClassification", ("Chord.Full.isolate", "Chord.Blind.mixed",
                                        "Chord.Frame.line", "Chord.confined",
                                        "Chord.Moment.conditional", "Chord.symmetric_square",
                                        "Chord.shear", "Chord.structure_of",
                                        "Chord.classification", "Chord.ternary")),
    "trace": ("TracePairs", ("Trace.push_degree", "Trace.push_zero", "Trace.neutral",
                           "Trace.quadratic_trace", "Trace.balanced", "Trace.homogeneous",
                           "Trace.constant_count", "Trace.pairs")),
    "holes": ("HoleClassification", ("Hole.polynomial_iff", "Hole.boolean_iff",
                                    "Hole.local_iff", "Hole.sharp",
                                    "Hole.local_classification", "Hole.shared_sharp")),
    "labels": ("RadoMixed", ("Rado.independent_iff", "Rado.Enough.compatible_iff",
                             "Rado.fits_iff", "Rado.symmetric_iff",
                             "Rado.prescribed_tables", "Rado.Complete.quotas",
                             "Rado.Complete.prescribe", "Rado.sign_cost", "Rado.box")),
    "measure": ("LocusProjection", ("Locus.Grid.menu", "Locus.Grid.level",
                                  "Locus.Exact.slice", "Locus.Exact.hybrid",
                                  "Locus.projected", "Locus.extended")),
    "turn": ("TurnSharp", ("Turn.Test.no_square", "Turn.Test.restrict", "Turn.Test.no_link",
                           "Turn.Test.cover", "Turn.Test.rigidity", "Turn.Test.sharp",
                           "Turn.obstruction", "Turn.ternary")),
    "triples": ("TrioControl", ("Trio.Exact.iff", "Trio.support_three", "Trio.minimum",
                               "Trio.classify", "Trio.full", "Trio.Exact.copies",
                               "Trio.separation", "Trio.control")),
    "secant": ("SecantQuadratic", ("Secant.price_at", "Secant.between", "Secant.certify",
                                  "Secant.from_count", "Secant.sharp", "Secant.Small.good")),
    "triangular": ("TriangularReduction", ("Minor.weighted", "Minor.Good.full",
                                      "Minor.diagonal_expand", "Minor.extend", "Minor.triangular",
                                      "Minor.by_collisions", "Minor.collision_sum",
                                      "Minor.collision_max", "Minor.kernel_bound",
                                      "Minor.sparse", "Minor.constant_minor", "Minor.affine_det",
                                      "Minor.reduction", "Minor.dimension")),
    "minors": ("MinorChain", ("Minor.transfer", "Minor.determinant", "Minor.coefficient",
                             "Minor.assemble", "Minor.represents", "Minor.layer",
                             "Minor.Chain.sharp", "Minor.obstruction", "Minor.flat")),
    "tensor": ("TensorEntropy", ("Tensor.retain", "Tensor.conditional", "Tensor.compose",
                                "Tensor.duality", "Tensor.Bound.factor", "Tensor.slots_cross",
                                "Tensor.exact_cross", "Tensor.uniform_entropy")),
    "mass": ("MassObstruction", ("Mass.Shared.lift", "Mass.balanced",
                                   "Mass.Funds.shear", "Mass.Shared.plane",
                                   "Mass.Chain.sharp", "Mass.obstruction", "Mass.flat")),
    "blocks": ("JetLayers", ("Jet.scalar_test", "Jet.block", "Jet.Wide.batch",
                            "Jet.det_order", "Jet.Wide.pencil", "Jet.Layers.sharp",
                            "Jet.flat")),
    "planes": ("PlaneObstruction", ("Plane.Two.four", "Plane.Layers.sharp",
                                 "Plane.third_bound", "Plane.obstruction")),
    "flags": ("FlagFlat", ("Flag.Ordered.bound", "Flag.Triangular.sharp",
                         "Flag.Smaller.line", "Flag.Smaller.rank", "Flag.flat")),
    "products": ("PeirceFlat", ("Peirce.Laws.full", "Peirce.Laws.gap",
                               "Peirce.Laws.equality", "Peirce.sharp",
                               "Peirce.failure")),
    "squares": ("TallyEstimate", ("Top.diagonal", "Tally.estimate")),
    "matching": ("CrossSharp", ("Cross.normal", "Cross.Ternary.obstruction")),
}


def export(target):
    external = {}
    local = {}

    def visit(name):
        if name in local:
            return
        if name.startswith("Mathlib."):
            external[name] = True
            return
        if not name.startswith(PREFIX):
            raise ValueError(f"Unexpected dependency {name}")
        path = BASE / (name.replace(".", "/") + ".lean")
        body = []
        for line in path.read_text(encoding="utf-8").splitlines():
            if line.startswith("import "):
                visit(line.split()[1])
            else:
                # Flattening brings the topological NormalSpace into scope too.
                if line.startswith("open "):
                    line = line.replace(" NormalSpace", f" {PREFIX}NormalSpace")
                body.append(line)
        local[name] = "\n".join(body).strip()

    root, reports = TARGETS[target]
    visit(PREFIX + root)
    print(*(f"import {name}" for name in external), sep="\n", end="\n\n")
    print(*local.values(), sep="\n\n", end="\n\n")
    for item in reports:
        print(f"#print axioms {PREFIX}{item}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=TARGETS, nargs="?", default="slice")
    export(parser.parse_args().target)
