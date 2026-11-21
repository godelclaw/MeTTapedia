import MettapediaFourColor.OriginalWheelRegionDensity
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.SourceRegionEuler.exact_rank,
    ``FourColor.SourceRegionEuler.internal_edges_le,
    ``FourColor.SourceRegionEuler.total_faces,
    ``FourColor.SourceRegionDualBoundary.incident_edges_le,
    ``FourColor.SourceRegionDualBoundary.cut_edges_map,
    ``FourColor.SourceRegionDualBoundary.bound,
    ``FourColor.SourceRegionDensity.colourable_or_bound,
    ``FourColor.OriginalWheelRegionDensity.core_large,
    ``FourColor.OriginalWheelRegionDensity.exterior_large,
    ``FourColor.OriginalWheelRegionDensity.supplied]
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
    if root == ``FourColor.SourceRegionDensity.colourable_or_bound then
      for required in [``FourColor.SourceRegionEuler.exact_rank,
          ``FourColor.SourceRegionDualBoundary.bound,
          ``FourColor.NativeFiveSixDual.cyclic_five,
          ``FourColor.NativeFivePortSourceColouring.colourable_of_cut] do
        unless seen.contains required do
          throwError m!"Missing source density construction: {required}"
    if root == ``FourColor.OriginalWheelRegionDensity.supplied then
      for required in [``FourColor.SourceRegionDensity.colourable_or_bound,
          ``FourColor.OriginalWheelConnectedFibres.continued_shores,
          ``FourColor.OriginalWheelConnectedFibres.continued_boundary,
          ``FourColor.OriginalWheelRegionDensity.core_large,
          ``FourColor.OriginalWheelRegionDensity.exterior_large] do
        unless seen.contains required do
          throwError m!"Missing actual wheel region consumer: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Original source density: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Two connected \
    original shores of at least seven vertices either satisfy the density \
    bound or supply a nontrivial dual five-cut and an independent complete \
    source colouring. A marked continued wheel supplies both size guards \
    when its simple core has degree at least seven. Native resource \
    translation, universal saturated continuation and small bases remain open."

#check FourColor.SourceRegionDensity.colourable_or_bound
#check FourColor.OriginalWheelRegionDensity.supplied
