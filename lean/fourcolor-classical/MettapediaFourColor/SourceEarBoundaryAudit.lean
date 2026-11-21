import MettapediaFourColor.SourceEarRegionEdges
import Lean.Util.CollectAxioms

/-! Audit of original facial-sector supply and the complete joint ear boundary. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.SourceRegionFaceSupply.pure_at,
    ``FourColor.SourceRegionFaceSupply.impure_at,
    ``FourColor.SourceRegionFaceSupply.mixed_at,
    ``FourColor.SourceEarBoundaryPacking.exterior_count,
    ``FourColor.SourceEarBoundaryPacking.outside_neighbour,
    ``FourColor.SourceEarBoundaryPacking.mixed,
    ``FourColor.SourceEarBoundaryPacking.bound_and_cover,
    ``FourColor.SourceEarBoundaryNormal.exact_boundary,
    ``FourColor.SourceEarBoundaryNormal.cut_endpoints,
    ``FourColor.SourceEarBoundaryNormal.supplied,
    ``FourColor.SourceEarRegionEdges.count,
    ``FourColor.SourceEarRegionEdges.covered]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Bulk, `FourColor.Present, `FourColor.Reduce,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.GraphBackedVertexMinimalTaitCounterexample,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all,
    `FourColor.NativeSourceReturnFrontier.SourceSmaller,
    `FourColor.NativeTwoSeamContinuation.Smaller,
    `FourColor.SourceRegionDensity.colourable_or_bound,
    `FourColor.NativeFivePortSourceColouring.colourable_of_cut,
    `FourColor.NativeSevenOdd.colourable]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
    unless env.contains root do throwError m!"Missing theorem: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden dependency in {root}: {name}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.SourceEarBoundaryNormal.supplied then
      for required in [``FourColor.NativeEarBatch.supplied,
          ``FourColor.SourceEarBoundaryPacking.exterior_count,
          ``FourColor.SourceRegionFaceSupply.pure_at,
          ``FourColor.SourceEarBoundaryPacking.outside_neighbour,
          ``FourColor.SourceFacePacking.bound_and_cover,
          ``FourColor.SourceRegionEuler.exact_rank,
          ``FourColor.SourceRegionDualBoundary.bound,
          ``FourColor.SourceCollapsedRegionAccount.account,
          ``FourColor.SourceJointEarColouring.ear_budget,
          ``FourColor.SourceJointEarAbsorption.source_fibres,
          ``FourColor.SourceJointEarAbsorption.source_single] do
        unless seen.contains required do
          throwError m!"Missing actual original ear-boundary obligation: {required}"
    if root == ``FourColor.SourceEarRegionEdges.covered then
      for required in [``FourColor.SourceEarBoundaryNormal.exact_boundary,
          ``FourColor.SourceEarRegionEdges.count] do
        unless seen.contains required do
          throwError m!"Missing complete original internal edge coverage: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Supplied original ear boundaries: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Actual source \
    degrees and singleton exterior fibres supply both facial sectors. \
    At twelve-odd saturation the enlarged original region contains exactly \
    one pentagon per selected ear and exposes exactly two cut edges per ear. \
    Every cut edge joins an actual selected original ear to the old core, \
    and every original internal edge meets a selected source triangle. \
    Compatible four/five-ear colouring, universal source admission and \
    independent original small bases remain open."

#check FourColor.SourceEarBoundaryNormal.supplied
