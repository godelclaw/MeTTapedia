"""Audit priced witnesses and the earlier construction index in one Lean environment."""

import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE.parent))
from construction.audit import declarations, verify

ADDITIONS = {
    "PricedAudit.lean": 72,
    "BudgetTransportAudit.lean": 51,
    "compatible/priced/Bridge.lean": 10,
    "WitnessValuationAudit.lean": 19,
    "ColumnPartitionAudit.lean": 12,
    "PetersenAudit.lean": 40,
    "SpokeFitAudit.lean": 35,
    "DynamicCoverAudit.lean": 71,
    "ProfileAudit.lean": 121,
    "PeelAudit.lean": 43,
    "ColourCutAudit.lean": 67,
    "LaurentAudit.lean": 58,
    "RatioClassesAudit.lean": 7,
    "MonicAudit.lean": 21,
    "QuarticAudit.lean": 37,
    "EdgeLayerAudit.lean": 47,
    "CubeVariationAudit.lean": 30,
    "WeightMinorAudit.lean": 56,
    "SwitchCutAudit.lean": 76,
    "PrefixRankAudit.lean": 56,
    "PowerElementaryAudit.lean": 62,
    "IntegralWidthAudit.lean": 27,
    "BezoutWidthAudit.lean": 19,
    "CutGapAudit.lean": 41,
    "CentralTraceAudit.lean": 73,
    "VertexFactorAudit.lean": 18,
    "ScalarAdviceAudit.lean": 25,
    "PureAdviceAudit.lean": 24,
    "AdviceAlgebraAudit.lean": 15,
    "RoundCapacityAudit.lean": 57,
    "CoverChoiceAudit.lean": 27,
    "SymmetricChainsAudit.lean": 16,
    "InversionBatchesAudit.lean": 33,
    "CirculationRoundingAudit.lean": 19,
    "BalancedChainsAudit.lean": 24,
    "LexChainsAudit.lean": 28,
    "PersistentChoiceAudit.lean": 44,
    "PrimitiveRowsAudit.lean": 49,
    "MonomialChartAudit.lean": 23,
    "LaminarMinorsAudit.lean": 28,
    "WideMinorsAudit.lean": 44,
    "TightWeightsAudit.lean": 19,
    "ReachableRowsAudit.lean": 23,
    "DisjointCosetsAudit.lean": 36,
    "GenericCompletionAudit.lean": 44,
    "BinaryRealizationAudit.lean": 22,
    "KernelDerivativeAudit.lean": 12,
    "CrossExchangeAudit.lean": 14,
    "AssignmentTraceAudit.lean": 28,
    "CoordinateSpaceAudit.lean": 12,
    "SharpPairsAudit.lean": 16,
    "BooleanEndpointAudit.lean": 17,
    "SharpCofactorsAudit.lean": 10,
    "ArrayWidthAudit.lean": 18,
    "ColourBiasAudit.lean": 37,
    "TreeBiasAudit.lean": 28,
    "BranchCountAudit.lean": 30,
    "ProfileLiftAudit.lean": 34,
    "MenuForceAudit.lean": 27,
    "BinaryGridAudit.lean": 27,
    "ForestCutAudit.lean": 27,
    "CycleListsAudit.lean": 33,
    "DistinctGraphAudit.lean": 36,
    "ListObstructionAudit.lean": 24,
    "ListBranchAudit.lean": 20,
    "CycleVolumeAudit.lean": 27,
    "NearlyFullAudit.lean": 26,
    "TaggedWitnessAudit.lean": 48,
    "TaggedChainAudit.lean": 13,
    "MarkedListsAudit.lean": 41,
    "TableRestrictionAudit.lean": 17,
    "MarkedTableAudit.lean": 41,
    "MarkedWidthAudit.lean": 38,
    "CycleIsolationAudit.lean": 25,
    "MarkedVolumeAudit.lean": 22,
    "TwoPriceAudit.lean": 33,
    "LeafExtremumAudit.lean": 29,
    "CubicTestAudit.lean": 72,
    "CubicConeAudit.lean": 13,
    "SignProductAudit.lean": 29,
    "SchurCodeAudit.lean": 38,
    "SchurCutAudit.lean": 60,
    "SchurSquareAudit.lean": 13,
    "SchurMDSAudit.lean": 21,
    "SchurPairAudit.lean": 36,
    "SchurMergeAudit.lean": 33,
    "SchurLetterAudit.lean": 37,
    "SchurShapeAudit.lean": 30,
    "SchurNineAudit.lean": 26,
    "SchurCircuitAudit.lean": 31,
    "SchurRepeatAudit.lean": 21,
    "SchurTripleAudit.lean": 13,
    "SchurDoubleAudit.lean": 23,
    "SchurFiveAudit.lean": 11,
    "SchurNormalizeAudit.lean": 14,
    "SchurEntryAudit.lean": 6,
    "SignFiveAudit.lean": 15,
    "PatternRateAudit.lean": 31,
    "CostDualAudit.lean": 11,
    "TropicalMenuAudit.lean": 35,
    "PriceRegisterAudit.lean": 10,
    "PriceResolutionAudit.lean": 25,
    "PhaseChoiceAudit.lean": 21,
    "GaussianTermAudit.lean": 48,
    "GaussianStarAudit.lean": 44,
    "GaussianRayAudit.lean": 22,
    "GaussianDualAudit.lean": 30,
    "GaussianCoverAudit.lean": 13,
    "GaussianSharpAudit.lean": 13,
    "FixedWitnessAudit.lean": 73,
    "EdgePackingAudit.lean": 65,
    "EdgeRankAudit.lean": 31,
    "SubsetTestAudit.lean": 59,
    "ResidualKernelAudit.lean": 33,
    "TestTensorAudit.lean": 25,
    "SquarePairAudit.lean": 37,
    "CoreMinorAudit.lean": 48,
    "IdealLossAudit.lean": 58,
    "LayerRateAudit.lean": 16,
    "PlaceArcAudit.lean": 20,
    "FourPlaceAudit.lean": 33,
    "JointRankAudit.lean": 39,
    "MenuSumAudit.lean": 25,
    "BinaryCutAudit.lean": 30,
    "CommonItemAudit.lean": 37,
    "PublicBitsAudit.lean": 26,
    "IntervalBoxesAudit.lean": 13,
    "BlockLiftAudit.lean": 25,
    "CubePriceAudit.lean": 30,
    "BalancedCoverAudit.lean": 30,
    "IntegerThreeAudit.lean": 29,
    "FrameCountAudit.lean": 34,
    "IntegralPermanentAudit.lean": 24,
    "CutChainAudit.lean": 31,
    "PermutationCutsAudit.lean": 33,
    "EdgeWidthAudit.lean": 30,
    "SubsetABPAudit.lean": 45,
    "OrderedBlocksAudit.lean": 19,
    "BlockMobiusAudit.lean": 17,
    "CycleMaskAudit.lean": 29,
    "InvariantMaskAudit.lean": 26,
    "MaskUniqueAudit.lean": 25,
    "SignedSearchAudit.lean": 18,
    "ClauseLiftAudit.lean": 44,
    "FractionalSearchAudit.lean": 8,
    "ProfileTilingAudit.lean": 20,
    "MaskOptimalAudit.lean": 1,
    "VertexLiftAudit.lean": 23,
    "MirrorPriceAudit.lean": 38,
    "ParityPriceAudit.lean": 70,
    "RepeatChainAudit.lean": 75,
    "ComparisonAudit.lean": 43,
    "ProofPullbackAudit.lean": 39,
    "PrivateCutAudit.lean": 26,
    "ChainGraphAudit.lean": 33,
    "ClauseGraphAudit.lean": 26,
    "LatticePackingAudit.lean": 42,
    "QuantileAudit.lean": 55,
    "SortedPriceAudit.lean": 42,
    "TournamentOrderAudit.lean": 26,
    "BlockGluingAudit.lean": 47,
    "ShortHingeAudit.lean": 25,
    "LocalDistributionAudit.lean": 26,
    "SignedMarginalAudit.lean": 128,
    "IntegralSectionAudit.lean": 87,
    "RectangleLawAudit.lean": 70,
    "compatible/priced/agreement/coupling/Bridge.lean": 130,
    "LinearBudgetAudit.lean": 30,
    "SortedBudgetAudit.lean": 24,
    "ThreePointAudit.lean": 95,
    "ConditionalGridAudit.lean": 36,
    "KernelLiftAudit.lean": 78,
    "FairCubeAudit.lean": 59,
    "BalanceTreeAudit.lean": 62,
    "RootPackingAudit.lean": 71,
    "BalancedCubeAudit.lean": 40,
    "CrossMassAudit.lean": 29,
    "CrossReadAudit.lean": 53,
    "SkipLawAudit.lean": 68,
    "SkipTraceAudit.lean": 37,
    "SkipEdgeAudit.lean": 33,
    "SkipMaskAudit.lean": 31,
    "SkipSparseAudit.lean": 43,
    "SkipLoadAudit.lean": 37,
    "SkipProgramAudit.lean": 29,
    "SkipHostsAudit.lean": 47,
    "SharedNotAudit.lean": 33,
    "SwitchMenuAudit.lean": 22,
    "SwitchFaceAudit.lean": 48,
    "GateBudgetAudit.lean": 88,
    "DisjunctionCostAudit.lean": 44,
    "ThresholdCostAudit.lean": 50,
    "NestedCostAudit.lean": 38,
    "CommonPhaseAudit.lean": 66,
    "WitnessCountAudit.lean": 109,
    "BooleanSliceAudit.lean": 158,
    "CoincidentAudit.lean": 55,
    "ExtensionQueriesAudit.lean": 57,
    "ReadPartitionAudit.lean": 16,
    "ProjectionAdviceAudit.lean": 51,
    "AdviceDiagonalAudit.lean": 10,
    "DecisionObserverAudit.lean": 52,
    "ObserverDensityAudit.lean": 55,
    "OrderDisclosureAudit.lean": 82,
}


def combined():
    base, checks = declarations()
    imports = set(base)
    for name, count in ADDITIONS.items():
        lines = (ROOT / name).read_text(encoding="utf-8").splitlines()
        imports.update(line for line in lines if line.startswith("import "))
        extra = [line for line in lines if line.startswith("#print axioms ")]
        if len(extra) != count:
            raise ValueError(f"{name} has {len(extra)} declarations, expected {count}")
        checks.extend(extra)
    if len(set(checks)) != len(checks):
        raise ValueError("Duplicate declaration")
    return sorted(imports), checks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--targets", action="store_true", help="print the modules to build")
    imports, checks = combined()
    if parser.parse_args().targets:
        print(" ".join(line.removeprefix("import ") for line in imports))
        return
    body = "\n".join(imports + checks) + "\n"
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "CheckPriced.lean"
        path.write_text(body, encoding="utf-8")
        run = subprocess.run(["lean", str(path)], text=True, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT)
        if run.returncode:
            print(run.stdout, end="")
            run.check_returncode()
        n = verify(path.stem, body, run.stdout)
    print(f"Checked {n} distinct declarations together across {len(imports)} imports.")


if __name__ == "__main__":
    main()
