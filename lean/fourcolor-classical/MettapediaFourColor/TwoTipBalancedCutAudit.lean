import MettapediaFourColor.OriginalTwoTipPentagonalFrontier
import MettapediaFourColor.PentagonalSourceCapReconstruction
import Lean.Util.CollectAxioms

/-! Audit the geometric supplier, strict child admission and full source consumers. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let geometry := [``FourColor.NativeLowDegreeOddBudget.budget,
    ``FourColor.NativeThreeStarRebase.admission,
    ``FourColor.NativeThreeStarRebase.strict,
    ``FourColor.DiskBoundaryArcChord.high_inside,
    ``FourColor.IndexedDiskReflection.geometry,
    ``FourColor.DiskBoundaryShortChord.avoid_two,
    ``FourColor.DiskBoundaryShortChord.avoid_four,
    ``FourColor.DiskBoundaryShortChord.endpoint_four,
    ``FourColor.ShortOuterLobe.triangle,
    ``FourColor.ShortOuterLobe.quadrilateral,
    ``FourColor.ShortOuterLobe.pentagon,
    ``FourColor.TwoTipOuterRuns.closing_corner,
    ``FourColor.TwoTipRimContactSeparation.induced_four_collision,
    ``FourColor.TwoTipOuterSeparation.injective,
    ``FourColor.TwoTipOuterSeparation.no_four,
    ``FourColor.TwoTipOuterIncidence.circuit_injective,
    ``FourColor.TwoTipOuterDisk.reading,
    ``FourColor.TwoTipOuterDisk.interior_minimum,
    ``FourColor.TwoTipOuterDisk.chord_extra,
    ``FourColor.TwoTipOuterChord.antipodal,
    ``FourColor.FiveCycleSectorDegrees.sector,
    ``FourColor.TwoTipChordSectors.before_sector,
    ``FourColor.TwoTipChordSectors.after_sector,
    ``FourColor.BalancedFiveCycleSupply.profiles,
    ``FourColor.TwoTipBalancedCut.supplied,
    ``FourColor.TwoTipIndependentCluster.inside_connected,
    ``FourColor.TwoTipIndependentCluster.outside_connected,
    ``FourColor.TwoTipIndependentCoreDegree.triangle_budget,
    ``FourColor.TwoTipIndependentAnchorDegree.two_digons,
    ``FourColor.TwoTipIndependentNormalForm.core_bound,
    ``FourColor.TwoTipIndependentNormalForm.odd_budget,
    ``FourColor.TwoTipIndependentNormalForm.strict,
    ``FourColor.TwoTipIndependentWitness.reconstruct]
  let colourings := [``FourColor.FiveCycleCapAdmission.colourable,
    ``FourColor.PentagonalSourceCapReconstruction.colourable,
    ``FourColor.TwoTipPentagonalContinuation.colourable,
    ``FourColor.TwoTipSeparatedContinuation.colourable,
    ``FourColor.TwoTipSeparatedContinuation.colourable_all,
    ``FourColor.OriginalTwoTipPentagonalFrontier.supplied]
  let roots := geometry ++ colourings
  let native := ``FourColor.NativeTwoSeamContinuation.Smaller
  let source := ``FourColor.NativeSourceReturnFrontier.SourceSmaller
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Present, `FourColor.Reduce, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.P2Replay62, `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.GraphBackedVertexMinimalTaitCounterexample,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mustUse := [(``FourColor.TwoTipOuterSeparation.no_four,
      [``FourColor.TwoTipOuterRuns.closing_corner,
        ``FourColor.TwoTipRimContactSeparation.induced_four_collision,
        ``FourColor.ShortOuterLobe.triangle, ``FourColor.ShortOuterLobe.triangle_of_last,
        ``FourColor.ShortOuterLobe.quadrilateral_of_middle,
        ``FourColor.ShortOuterLobe.pentagon]),
    (``FourColor.TwoTipBalancedCut.supplied,
      [``FourColor.TwoTipOuterChord.antipodal, ``FourColor.BalancedFiveCycleSupply.profiles,
        ``FourColor.TwoTipChordSectors.before_sector, ``FourColor.TwoTipChordSectors.after_sector]),
    (``FourColor.FiveCycleCapAdmission.colourable,
      [``FourColor.NativeThreeStarRebase.admission, ``FourColor.FiveCycleFanFillings.strict_cone,
        ``FourColor.NativeCoveredFourContinuation.colourable,
        ``FourColor.FiveCycleNativeFanReconstruction.reconstruct]),
    (``FourColor.TwoTipSeparatedContinuation.colourable,
      [``FourColor.TwoTipIndependentNormalForm.odd_budget,
        ``FourColor.TwoTipIndependentNormalForm.strict,
        ``FourColor.TwoTipIndependentWitness.reconstruct_of_independent,
        ``FourColor.TwoTipOuterSeparation.no_four_of_distinct,
        ``FourColor.NativeSimpleNormalization.normalize,
        ``FourColor.TwoTipBalancedCut.supplied_of_rigid]),
    (``FourColor.TwoTipSeparatedContinuation.colourable_all,
      [``FourColor.TwoTipOuterSeparation.distinct_of_adjacent,
        ``FourColor.TwoTipIndependentWitness.reconstruct_of_independent,
        ``FourColor.TwoTipPairedFan.reconstruct,
        ``FourColor.TwoTipBalancedCut.supplied_of_rigid,
        ``FourColor.TwoTipRepeatedExtraContinuation.colourable]),
    (``FourColor.OriginalTwoTipPentagonalFrontier.supplied,
      [source, ``FourColor.OriginalTwoTipRepeatedExtraFrontier.supplied,
        ``FourColor.TwoTipSeparatedContinuation.colourable,
        ``FourColor.TwoTipPentagonalContinuation.colourable,
        ``FourColor.TwoTipBalancedCut.supplied_of_rigid,
        ``FourColor.FiveCycleNativeCone.strict_darts])]
  let mut all : NameSet := {}
  for root in roots do
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden pentagonal continuation dependency in {root}: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if geometry.contains root then
      if seen.contains native || seen.contains source then
        throwError m!"Unexpected parent induction in geometric root {root}"
    else
      unless seen.contains native do
        throwError m!"Expected explicit native induction in {root}"
      let consumesSource := root == ``FourColor.OriginalTwoTipPentagonalFrontier.supplied ||
        root == ``FourColor.TwoTipSeparatedContinuation.colourable_all
      if seen.contains source != consumesSource then
        throwError m!"Unexpected source induction scope in {root}"
    for (consumer,dependencies) in mustUse do
      if consumer == root then
        for dependency in dependencies do
          unless seen.contains dependency do
            throwError m!"Missing required dependency in {root}: {dependency}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Balanced pentagonal continuation: {roots.length} roots, \
    {all.toList.length} declarations, standard axioms only."
