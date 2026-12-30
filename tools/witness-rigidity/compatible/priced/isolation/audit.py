"""Check the selection, priced witness and construction declarations together."""

import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
from audit import combined as priced, verify

ADDITIONS = {
    "ProbeProjectionAudit.lean": 62,
    "LabelCoverAudit.lean": 35,
    "PrefixSelectionAudit.lean": 58,
    "PrefixPolynomialAudit.lean": 14,
    "PrefixValidityAudit.lean": 14,
    "LabelLogarithmAudit.lean": 39,
    "LabelBasisAudit.lean": 8,
    "PrefixFixedAudit.lean": 21,
    "IsolationPerturbAudit.lean": 22,
    "GapPricesAudit.lean": 28,
    "GapHostsAudit.lean": 26,
    "GapSelectionAudit.lean": 20,
    "TripleSelectorAudit.lean": 35,
    "TripleLargeAudit.lean": 28,
    "PrivateMemoryAudit.lean": 28,
    "PrivateGraphAudit.lean": 25,
    "PrivateSquareAudit.lean": 21,
    "TripleDichotomyAudit.lean": 28,
    "PercentPartnersAudit.lean": 13,
    "PercentSavingsAudit.lean": 24,
    "PercentPriceAudit.lean": 40,
    "PercentStarPriceAudit.lean": 9,
    "PercentBalanceAudit.lean": 16,
    "SpliceBalanceAudit.lean": 46,
    "SpliceSinkAudit.lean": 8,
    "PercentRichAudit.lean": 26,
    "PercentTotalsAudit.lean": 21,
    "PercentCapacityAudit.lean": 16,
    "PercentHundredAudit.lean": 11,
    "PercentCoverAudit.lean": 13,
    "ReplicationHostsAudit.lean": 34,
    "ReplicationObserveAudit.lean": 28,
    "ReplicationPrefixAudit.lean": 7,
    "AdviceSharpAudit.lean": 25,
    "AdviceRandomAudit.lean": 17,
    "AdviceRateAudit.lean": 34,
    "LabelThresholdAudit.lean": 44,
    "LabelLookupAudit.lean": 27,
    "AdviceCompactAudit.lean": 20,
    "IsolationSlopeAudit.lean": 17,
    "LabelMinimaxAudit.lean": 29,
    "LabelWorstAudit.lean": 36,
    "LabelPostAudit.lean": 11,
    "LabelSuccinctAudit.lean": 21,
    "PricedEditedAudit.lean": 11,
    "IsolationNormalAudit.lean": 30,
    "AdviceEdgeLawAudit.lean": 25,
    "LabelEqualityAudit.lean": 26,
    "AdviceIntervalAudit.lean": 20,
    "LabelAffordableAudit.lean": 29,
    "AdviceBeyondAudit.lean": 40,
    "WitnessCutBudgetAudit.lean": 38,
    "WitnessCutBarrierAudit.lean": 20,
    "ReadProductRecordsAudit.lean": 27,
    "HybridMassAudit.lean": 33,
    "GatePiecesLargeAudit.lean": 24,
    "GatePiecesContrastAudit.lean": 10,
    "ReadProductTransportAudit.lean": 21,
    "FiniteCouplingScaleAudit.lean": 27,
    "FiniteCouplingAssignAudit.lean": 12,
    "GatePiecesCoupledAudit.lean": 34,
    "FiniteCouplingSpernerAudit.lean": 18,
    "FiniteCouplingPowerAudit.lean": 25,
    "LadderLawAudit.lean": 22,
    "ServiceLawAudit.lean": 47,
    "ServiceExistenceAudit.lean": 33,
    "ServiceDetectionAudit.lean": 24,
    "ServiceWalkAudit.lean": 26,
    "ServiceGlobalAudit.lean": 41,
    "ServiceRepairTestAudit.lean": 41,
    "SpliceThresholdAudit.lean": 30,
    "ServiceTwoExampleAudit.lean": 38,
    "ServiceCycleAudit.lean": 34,
    "SpliceSignalAudit.lean": 20,
    "ServiceRepetitionAudit.lean": 35,
    "ServiceCrossoverAudit.lean": 28,
    "ServiceGapRowsAudit.lean": 48,
    "ServiceGapProductAudit.lean": 32,
    "WitnessCutSupplyAudit.lean": 30,
    "BoundedPhysicalAudit.lean": 18,
    "BoundedUniversalAudit.lean": 14,
    "BoundedSharpAudit.lean": 20,
    "WitnessCutContrastAudit.lean": 13,
    "EluderExactAudit.lean": 32,
    "WitnessCutOracleAudit.lean": 37,
    "ArcSampleLargeAudit.lean": 52,
    "SelectiveBankUpperAudit.lean": 62,
    "PromiseDepthProductAudit.lean": 49,
    "PromiseDepthRateAudit.lean": 52,
    "PromiseDepthSharpAudit.lean": 30,
    "PromiseDepthShrinkingAudit.lean": 20,
    "SelectiveBankBridgeAudit.lean": 32,
    "AlphabetMinimumAudit.lean": 45,
    "ResidualMemoryExactAudit.lean": 47,
    "ResidualMemoryLocalAudit.lean": 19,
    "ResidualMemoryPullAudit.lean": 18,
    "AliasGrowthSharpAudit.lean": 49,
    "AddressMixBitsAudit.lean": 25,
    "AddressMixMassAudit.lean": 29,
    "AddressMixLowerAudit.lean": 16,
    "AddressMixRereadAudit.lean": 34,
    "AddressMixSharpAudit.lean": 10,
    "WalkMixBlockAudit.lean": 26,
    "WalkMixPowersAudit.lean": 17,
    "PrimeTableMassAudit.lean": 17,
    "PrimeTableLowerAudit.lean": 17,
    "PrimeTableFamilyAudit.lean": 13,
    "PrimeTableSharpAudit.lean": 12,
    "PrimeTableSupremumAudit.lean": 11,
    "BinaryLockBudgetAudit.lean": 24,
    "BinaryLockDecodeAudit.lean": 11,
    "BinaryLockHostsAudit.lean": 22,
    "PortLineMenuAudit.lean": 12,
    "PricedLayersConvexAudit.lean": 29,
    "PortLineHostsAudit.lean": 26,
    "PortLineLargeAudit.lean": 36,
    "AnchorGraphBlockAudit.lean": 43,
    "AnchorGraphGridAudit.lean": 57,
    "AnchorGraphOptimalAudit.lean": 17,
    "AnchorGraphReducedAudit.lean": 20,
    "AnchorOrderAggregateAudit.lean": 26,
    "AnchorOrderPotentialAudit.lean": 44,
    "AnchorOrderDichotomyAudit.lean": 27,
    "AnchorOrderIsolatedAudit.lean": 18,
    "AnchorOrderContrastAudit.lean": 10,
    "AnchorOrderPairedAudit.lean": 27,
    "AnchorOrderSeparationAudit.lean": 32,
    "AnchorOrderOptimumAudit.lean": 14,
    "AnchorOrderCoveringAudit.lean": 20,
    "AnchorOrderOptimalBinsAudit.lean": 27,
    "AnchorOrderUnboundedAudit.lean": 14,
    "AnchorOrderFeasibilityAudit.lean": 31,
    "AnchorOrderHorizonAudit.lean": 34,
    "AnchorOrderBoundedRealAudit.lean": 41,
    "AnchorOrderCompleteAudit.lean": 31,
    "AnchorOrderEvenAudit.lean": 22,
    "AnchorOrderSearchAudit.lean": 25,
    "AnchorOrderSpectrumAudit.lean": 12,
    "AnchorOrderSmallExampleAudit.lean": 13,
    "AnchorOrderDyadicAudit.lean": 33,
    "AnchorOrderAsymptoticAudit.lean": 29,
    "AnchorOrderCycleSignsAudit.lean": 23,
    "FiberMonitorBoundAudit.lean": 21,
    "FiberMonitorIntersectionAudit.lean": 29,
    "FiberReserveCompilerAudit.lean": 30,
    "FiberReserveHostsAudit.lean": 17,
    "PercentCornerCoverAudit.lean": 32,
    "FiberCornerSizeAudit.lean": 33,
    "FiberCornerHostsAudit.lean": 11,
    "TriggerObstructionAudit.lean": 22,
    "TriggerDominanceAudit.lean": 40,
    "FiberLiftPolynomialAudit.lean": 22,
    "TriggerPrefixAudit.lean": 26,
    "TriggerToleranceAudit.lean": 34,
    "TriggerTightAudit.lean": 55,
    "TriggerExactSizeAudit.lean": 66,
    "TriggerRunnerUpAudit.lean": 63,
    "TriggerUniformMinimumAudit.lean": 58,
    "TriggerRadiusAudit.lean": 51,
    "TriggerNearAudit.lean": 38,
    "TriggerPeelRankAudit.lean": 64,
    "VertexCurveIsoperimetryAudit.lean": 63,
    "VertexCurveUpperAudit.lean": 34,
    "VertexCurveTiesAudit.lean": 24,
    "VertexCurveHereditaryAudit.lean": 24,
    "VertexCurveRankAudit.lean": 33,
    "VertexCurveGraphRateAudit.lean": 27,
    "VertexCurveFaceAudit.lean": 32,
    "PersistentProbePruneAudit.lean": 28,
    "PersistentProbeActionAudit.lean": 37,
    "PersistentProbeAttainAudit.lean": 39,
    "PairGroundControlAudit.lean": 35,
    "PairGroundPenaltyAudit.lean": 25,
    "PairGroundAmbientAudit.lean": 26,
    "PairGroundOutsideAudit.lean": 34,
    "PairGroundStabilityAudit.lean": 30,
    "PairGroundMaximumAudit.lean": 22,
    "PairGroundTradeAudit.lean": 7,
    "PairGroundGallaiAudit.lean": 25,
    "TwoFamiliesSharpAudit.lean": 30,
    "TwoFamiliesPromiseAudit.lean": 16,
    "TwoFamiliesEqualityAudit.lean": 36,
    "TwoFamiliesCommonAudit.lean": 31,
    "TwoFamiliesSublinearAudit.lean": 37,
    "TwoFamiliesLowerAudit.lean": 29,
    "TwoFamiliesPerfectAudit.lean": 34,
    "TwoFamiliesRateAudit.lean": 30,
    "TwoFamiliesCapacityAudit.lean": 43,
    "TwoFamiliesThresholdAudit.lean": 43,
    "ArraySpreadDisjointAudit.lean": 33,
    "ArraySpreadMonotoneAudit.lean": 44,
    "ArraySpreadLowerAudit.lean": 30,
    "NibbleInvariantAudit.lean": 48,
    "NibbleSharpAudit.lean": 41,
    "NibbleAbundanceAudit.lean": 37,
    "ArrayPlaneLimitAudit.lean": 29,
    "ArrayPlaneAssignmentAudit.lean": 17,
    "ArrayDesignEmbeddingAudit.lean": 16,
    "ArrayDesignDecompositionAudit.lean": 25,
    "ArrayDesignScheduleAudit.lean": 5,
    "ArrayAssemblyFiniteAudit.lean": 31,
    "ArrayScalePairsAudit.lean": 34,
    "ArrayScaleCrossoverAudit.lean": 20,
    "ArrayScaleThresholdAudit.lean": 28,
    "ArrayUpgradeUniformAudit.lean": 23,
    "ArrayUpgradeObstructionAudit.lean": 27,
    "ArrayUpgradeCoefficientAudit.lean": 22,
    "ArrayBandPartitionAudit.lean": 19,
    "ArrayBandWindowAudit.lean": 29,
    "ArrayBandUniformAudit.lean": 38,
    "ArrayAnchorAlignAudit.lean": 15,
    "ArrayAnchorEscapeAudit.lean": 24,
    "ArrayAnchorPanelAudit.lean": 16,
    "ArrayAnchorMomentAudit.lean": 17,
    "ArrayAnchorUpperAudit.lean": 25,
}


def combined():
    base, checks = priced()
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
        path = Path(tmp) / "CheckSelection.lean"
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
