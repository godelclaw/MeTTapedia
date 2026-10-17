import Mettapedia.GraphTheory.FourColor.L0NativeCyclicCutLowerBound
import Lean.Util.CollectAxioms

/-! Audit the direct native cyclic-three lower bound and independently
supplied geometry of an actual minimum small cyclic cut. No complete Four
Colour theorem, noncolourable-minimality hypothesis or colouring table
supplies these results. Cyclic-three and cyclic-four exclusion remain open. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``ThreeVertexCyclicCuts.cycle_survives_two,[]),
    (``ThreeVertexCyclicCuts.cyclic_three,[``ThreeVertexCyclicCuts.cycle_survives_two]),
    (``CyclicMinimumMatching.toggle_strict,[]),
    (``CyclicMinimumMatching.endpoint_unique,[``CyclicMinimumMatching.toggle_strict,``GoertzelV24FourEdgeCutBoundaryToggle.removeSideVertexRealization]),
    (``L0NativeCyclicCutLowerBound.source_regular,[``RotationSystemExactTransport.cubic]),
    (``L0NativeCyclicCutLowerBound.cyclic_three,[``ThreeVertexCyclicCuts.cyclic_three]),
    (``L0NativeCyclicCutLowerBound.small_cut_card,[``L0NativeCyclicCutLowerBound.cyclic_three]),
    (``L0NativeCyclicCutLowerBound.three_cut_connected_shores,[``L0NativeCyclicCutLowerBound.cyclic_three]),
    (``L0NativeCyclicCutLowerBound.minimum_cut_geometry,[``L0NativeCyclicCutLowerBound.small_cut_card,``L0NativeCyclicCutLowerBound.source_regular,``CyclicMinimumMatching.endpoint_unique,``GoertzelV24CyclicExactCutConnectedSides.induce_both_sides_connected_of_card_eq])]
  let allowed : List Name := [``propext,``Classical.choice,``Quot.sound]
  let forbidden : List Name := [
    `Mettapedia.GraphTheory.FourColor.GoertzelV24TwoEdgeCutMinimality.GraphBackedVertexMinimalTaitCounterexample,
    `sorryAx,
    `Lean.ofReduceBool,
    `FourColor,
    `MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData,
    `Mettapedia.GraphTheory.FourColor.L0SignedCountObstruction]
  let mut all : NameSet := {}
  for (root,required) in roots do
    let mut seen : NameSet := {}
    let mut todo := [root]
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
    for name in required do
      unless seen.contains name do
        throwError m!"Missing load-bearing dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Native cyclic-cut geometry: {roots.length} roots; {all.toList.length} declarations; \
    standard axioms only. Native three-vertex connectivity supplies cyclic \
    connectivity at least three. Any hypothetical small cyclic cut supplies \
    a minimum of size three or four, two connected actual shores and \
    distinct incident cut endpoints. Cubic degree is derived through exact \
    graph backing. No complete Four Colour theorem, noncolourable minimality \
    hypothesis or large legacy table supplies the proof. Excluding the \
    remaining sizes three and four and unrestricted L0 remain open."
