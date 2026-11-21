import MettapediaFourColor.OriginalWheelBoundaryColouring
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.SourceQuotientCounts.exterior_edges,
    ``FourColor.SourceQuotientCounts.vertices,
    ``FourColor.SourceQuotientCounts.region_degrees,
    ``FourColor.SourceCollapsedRegionAccount.core_degrees,
    ``FourColor.SourceCollapsedRegionAccount.account,
    ``FourColor.SourceCollapsedRegionAccount.saturated,
    ``FourColor.SourceRemoteDegree.preserved,
    ``FourColor.SourceParityLocalization.original_partition,
    ``FourColor.SourceParityLocalization.remote_degree,
    ``FourColor.SourceParityLocalization.bound,
    ``FourColor.SourceParityLocalization.saturated,
    ``FourColor.SourceBoundaryColouring.colourable_or_bound,
    ``FourColor.SourceBoundaryColouring.colourable_of_deficit,
    ``FourColor.SourceBoundaryColouring.one_ear_core_eight,
    ``FourColor.OriginalWheelBoundaryColouring.supplied,
    ``FourColor.OriginalWheelBoundaryColouring.core_eight]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Bulk, `FourColor.Present, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.ReferenceEvenWheelExclusion, `FourColor.ReferenceSixStarSupply,
    `FourColor.NativeTwoSeamContinuation.Smaller,
    `FourColor.NativeSourceReturnFrontier.SourceSmaller]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
    let some _ := env.find? root | throwError m!"Missing theorem: {root}"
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
    if root == ``FourColor.SourceBoundaryColouring.colourable_of_deficit then
      for required in [``FourColor.SourceCollapsedRegionAccount.account,
          ``FourColor.SourceQuotientCounts.exterior_edges,
          ``FourColor.SourceParityLocalization.bound,
          ``FourColor.SourceRemoteDegree.preserved,
          ``FourColor.SourceRegionDensity.colourable_or_bound,
          ``FourColor.NativeFivePortSourceColouring.colourable_of_cut] do
        unless seen.contains required do
          throwError m!"Missing actual source colouring obligation: {required}"
    if root == ``FourColor.OriginalWheelBoundaryColouring.supplied then
      for required in [``FourColor.SourceBoundaryColouring.colourable_of_deficit,
          ``FourColor.OriginalWheelSourceImage.continued,
          ``FourColor.SourceConnectedFibres.single_comp,
          ``FourColor.SourceConnectedFibres.comp,
          ``FourColor.OriginalWheelRegionDensity.core_large,
          ``FourColor.OriginalWheelRegionDensity.exterior_large] do
        unless seen.contains required do
          throwError m!"Missing continued wheel source geometry: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Original source boundary colouring: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Exact graph \
    accounts and remote degree preservation give complete original \
    colourings when the native odd boundary has a deficit. The degree-eight \
    core with at most three odd neighbours and twelve outside odd vertices \
    is solved on the stated source domain. Universal continuation, every \
    recursive source invariant and original small bases remain open."

#check FourColor.SourceBoundaryColouring.colourable_of_deficit
#check FourColor.OriginalWheelBoundaryColouring.core_eight
