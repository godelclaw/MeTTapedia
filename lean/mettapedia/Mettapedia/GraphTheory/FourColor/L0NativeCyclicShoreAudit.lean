import Mettapedia.GraphTheory.FourColor.L0NativeCyclicShoreGeometry
import Mettapedia.GraphTheory.FourColor.L0NativeCyclicCutAudit
import Lean.Util.CollectAxioms

/-! Audit the cardinality-uniform bridge-free shore theorem and its
independently supplied native minimum consumer. Cyclic-four or cyclic-five
connectivity and noncolourable minimality are not premises. Actual
boundary-cycle construction, peeling and unrestricted L0 remain open. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``CyclicMinimumShoreBridge.deletion_component_cycle,[``CyclicMinimumMatching.endpoint_unique,``GoertzelV24FourEdgeCutRetainedBridge.card_crossingSideDart_eq_card_add_two_of_cubic_of_noCycle]),
    (``CyclicMinimumShoreBridge.shore_bridge_free,[``CyclicMinimumShoreBridge.deletion_component_cycle]),
    (``L0NativeCyclicShoreGeometry.minimum_bridge_free_shores,[``L0NativeCyclicCutLowerBound.minimum_cut_geometry,``L0NativeCyclicCutLowerBound.source_regular,``CyclicMinimumShoreBridge.shore_bridge_free,``RotationSystemExactTransport.mapClass])]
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
  logInfo m!"Native minimum shores: {roots.length} roots; \
    {all.toList.length} declarations; standard axioms only. A minimum \
    small cubic cyclic cut with at least three edges has bridge-free \
    shores. The native consumer independently supplies that same minimum, \
    both connected shores and survival of each internal edge after its \
    own deletion. Actual cycle witnesses and disjoint port counts supply \
    the contradiction. No complete Four Colour theorem, noncolourable \
    minimality, cyclic-four or cyclic-five premise, or large legacy table \
    supplies the proof. Boundary cycles, inward peeling and general L0 \
    selection remain open."
