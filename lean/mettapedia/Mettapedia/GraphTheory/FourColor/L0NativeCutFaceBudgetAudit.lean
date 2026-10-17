import Mettapedia.GraphTheory.FourColor.CyclicCutFaceBudget
import Mettapedia.GraphTheory.FourColor.L0NativeCyclicCutAudit
import Lean.Util.CollectAxioms

/-! Audit actual crossing-face counting, two crossing occurrences per face,
exact pentagon-charged perimeter budgets and their independently supplied
native minimum-cut consumer. No inward peeled cut or successful exchange
is asserted by these budgets. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``CyclicCutFaceBudget.crossing_eq,[]),
    (``CyclicCutFaceBudget.face_count,[``CyclicCutFaceBudget.crossing_eq,``GoertzelV24PlanarBondBoundaryOrder.cutFacesHaveUniqueRetainedBoundaryDart_of_connected_sides,``GoertzelV24CutTransitionFaceCount.card_cutSideTransitionFaces_eq_crossingEdges_of_unique]),
    (``CyclicCutFaceBudget.face_crossings,[``CyclicCutFaceBudget.face_count]),
    (``CyclicCutFaceBudget.perimeter_budget,[``CyclicCutFaceBudget.face_count]),
    (``CyclicCutFaceBudget.pentagon_balance,[``CyclicCutFaceBudget.face_count]),
    (``CyclicCutFaceBudget.native_minimum_budget,[``L0NativeCyclicCutLowerBound.minimum_cut_geometry,``CyclicCutFaceBudget.pentagon_balance,``CyclicCutFaceBudget.face_crossings,``GoertzelV24RotationSystemPrimalGeometryTransport.graphData_faceOrbit_card_eq])]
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
  logInfo m!"Native cyclic-cut face budget: {roots.length} roots; \
    {all.toList.length} declarations; standard axioms only. Connected \
    actual shores supply exactly one touched face per cut edge and two \
    crossing dart occurrences per touched face. Actual pentagonal and \
    hexagonal lengths give perimeter plus touched pentagons equal to \
    six times the width, and excess after two crossings plus touched \
    pentagons equal to four times the width. The independently supplied \
    native minimum retains the same cut and source observations. No \
    complete Four Colour theorem, noncolourable minimality or legacy table \
    supplies the proof. No inward peeled cut, cyclic-five connectivity \
    or unrestricted L0 selection is claimed."
