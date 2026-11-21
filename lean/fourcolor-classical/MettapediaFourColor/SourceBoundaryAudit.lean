import MettapediaFourColor.SourceCoreFrontier
import MettapediaFourColor.OriginalWheelConnectedFibres
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.NativeCoreLink.injective,
    ``FourColor.NativeCoreLink.adjacent,
    ``FourColor.NativeCoreLink.complete,
    ``FourColor.NativeCoreLink.isCycle,
    ``FourColor.SourceCoreLink.boundary_iff,
    ``FourColor.SourceCoreLink.isCycle,
    ``FourColor.SourceCoreLink.at_core,
    ``FourColor.SourceCoreLink.native_six_vertex,
    ``FourColor.SourceDegreeFibre.native_six,
    ``FourColor.SourceCoreFrontier.supplied,
    ``FourColor.OriginalWheelConnectedFibres.continued_shores,
    ``FourColor.OriginalWheelConnectedFibres.continued_boundary]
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
    if root == ``FourColor.OriginalWheelConnectedFibres.continued_boundary then
      for required in [``FourColor.SourceCoreLink.at_core,
          ``FourColor.NativeCoreLink.complete,
          ``FourColor.OriginalWheelSourceImage.continued,
          ``FourColor.SourceConnectedFibres.single_comp] do
        unless seen.contains required do
          throwError m!"Missing actual source-boundary construction: {required}"
    if root == ``FourColor.SourceCoreFrontier.supplied then
      for required in [``FourColor.NativeSimpleSaturatedFrontier.remaining_cases,
          ``FourColor.SourceCoreLink.boundary_iff] do
        unless seen.contains required do
          throwError m!"Missing bounded complete original interface: {required}"
    if root == ``FourColor.SourceCoreLink.native_six_vertex then
      unless seen.contains ``FourColor.SourceDegreeFibre.unique_core_neighbour do
        throwError "Original degree-six attachment has not been derived"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Original ordered boundary: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Actual rotation \
    supplies an injective original circuit covering the complete crossing \
    interface. The saturated interface length is eight to sixteen. Every \
    unchanged degree-six boundary vertex has a unique original core \
    neighbour. Chords are retained. Consecutive attachment equality, other \
    cap preservation, universal continuation and original small bases \
    remain open."

#check FourColor.SourceCoreFrontier.supplied
#check FourColor.OriginalWheelConnectedFibres.continued_boundary
