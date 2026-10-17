import Mettapedia.GraphTheory.FourColor.L0NativeMinimumPerimeter
import Mettapedia.GraphTheory.FourColor.L0NativeMinimumPortBoundaryAudit
import Lean.Util.CollectAxioms

/-! Audit the actual joint boundary-dart injection and the same-source
native minimum boundary-length comparison. All cycles and their capped
root faces are supplied independently of colouring choice. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``CappedPortFaceIncidence.internal_step,[]),
    (``CappedPortFaceIncidence.touches_original_boundary,[``CappedPortFaceIncidence.internal_step]),
    (``CappedPortFaceIncidence.transition_compl,[]),
    (``CappedPortFaceIncidence.available_compl,[``CappedPortFaceIncidence.transition_compl]),
    (``CappedPortFaceIncidence.innerDarts_card,[]),
    (``CappedPortFaceIncidence.port_original_face_touched,[``CappedPortFaceIncidence.touches_original_boundary]),
    (``CappedPortFaceIncidence.port_internal_mem_available,[``CappedPortFaceIncidence.port_original_face_touched]),
    (``CappedPortFaceIncidence.two_port_faces_bound,[``CappedPortFaceIncidence.port_internal_mem_available,``CappedPortFaceIncidence.available_compl,``Fintype.card_le_of_injective]),
    (``CappedPortFaceIncidence.port_face_card,[``RetainedShoreFaceReturn.same_face_iff]),
    (``CappedPortFaceIncidence.touched_eq_cut_faces,[``CappedPortFaceIncidence.touched_compl]),
    (``CappedPortFaceIncidence.cut_port_dart_budget,[``CappedPortFaceIncidence.two_port_faces_bound,``CyclicCutFaceBudget.face_crossings]),
    (``RetainedShoreFaceReturn.port_boundary_cycle_on_face,[``RetainedShoreFaceReturn.capped_ports_cofacial,``RetainedShoreFaceReturn.port_reaches_internal,``InducedShoreRotation.rooted_cycle]),
    (``L0NativeMinimumPerimeter.boundary_exists,[``RetainedShoreFaceReturn.port_boundary_cycle_on_face]),
    (``L0NativeMinimumPerimeter.BoundaryCycle.length_eq,[``CappedPortFaceIncidence.port_face_card,``RotationSystemExactTransport.faceOrbit_card]),
    (``L0NativeMinimumPerimeter.minimum_perimeters,[``L0NativeCyclicShoreGeometry.minimum_bridge_free_shores_of_minimum,``L0NativeMinimumPerimeter.boundary_exists,``L0NativeMinimumPerimeter.BoundaryCycle.length_eq,``CappedPortFaceIncidence.cut_port_dart_budget,``CyclicCutFaceBudget.perimeter_budget])]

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
  logInfo m!"Native minimum boundary lengths: {roots.length} roots; \
    {all.toList.length} declarations; standard axioms only. The two actual \
    port-face internal-dart sets inject jointly into original noncrossing \
    occurrences of touched source faces. Exact stub suppression identifies \
    their cardinalities with the supplied simple boundary-cycle lengths. \
    Both cycles belong to the same native minimum; their sum is at most \
    the source-face excess, hence at most four times cut width. One boundary \
    has length at most twice that width. No complete Four Colour theorem, \
    noncolourable minimality, assumed cofaciality, cyclic-five premise or \
    new colouring table is used. This layer supplies actual boundary \
    lengths for subsequent inward-cut geometry."
