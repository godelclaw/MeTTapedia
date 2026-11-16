import MettapediaFourColor.NativeFiveCutGeometry
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.NativeInducedFiveCut.walk_cycle,
    ``FourColor.NativeInducedFiveCut.step_mem,
    ``FourColor.NativeInducedFiveCut.missing_vertex,
    ``FourColor.NativeInducedFiveCut.one_edge_per_face,
    ``FourColor.NativeInducedFiveCut.crossing_matching,
    ``FourColor.NativeInducedFiveCut.five_le_side,
    ``FourColor.NativeInducedFiveCut.exists_cyclic_cut,
    ``FourColor.NativeFiveShoreFilling.pure_face_count,
    ``FourColor.NativeFiveShoreFilling.pure_vertex,
    ``FourColor.NativeFiveShoreFilling.whole_star,
    ``FourColor.NativeFiveShoreFilling.five_shore_vertex,
    ``FourColor.NativeFiveShoreFilling.filling_of_shore,
    ``FourColor.NativeFiveShoreFilling.unfilled_large_shores,
    ``FourColor.ExactCutFaceBudget.face_count,
    ``FourColor.ExactCutFaceBudget.face_crossings,
    ``FourColor.ExactCutFaceBudget.perimeter_budget,
    ``FourColor.NativeFiveCutGeometry.unfilled_geometry]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.Present, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.P2Replay62, `FourColor.WheelComplete,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData, `FourColor.check_reducible_valid,
    `FourColor.check_reducible_valid_num, `FourColor.check_reducible_valid_at,
    `FourColor.Hypermap.MinimalCounterExample, `FourColor.MinimalExceptionalEmbedding,
    `FourColor.ReferenceEvenWheelExclusion, `FourColor.ReferenceSixStarSupply,
    `FourColor.InducedFiveCycleFilling, `FourColor.InducedFiveCycleShore,
    `FourColor.InducedFiveCycleCrossings,
    (Name.str `Mettapedia.GraphTheory.FourColor.GoertzelV24TwoEdgeCutMinimality
      "GraphBackedVertexMinimalTaitCounterexample"),
    `Mettapedia.GraphTheory.FourColor.L0TwoFaceMinimumRepair,
    `Mettapedia.GraphTheory.FourColor.L0NativeTwoFaceRepair]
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
    if root == ``FourColor.NativeFiveCutGeometry.unfilled_geometry then
      for required in [``FourColor.NativeInducedFiveCut.exists_cyclic_cut,
        ``FourColor.NativeFiveShoreFilling.filling_of_shore,
        ``FourColor.NativeFiveShoreFilling.pure_face_count,
        ``FourColor.ExactCutFaceBudget.face_crossings,
        ``FourColor.ExactCutFaceBudget.perimeter_budget] do
        unless seen.contains required do
          throwError m!"Missing geometric consumer dependency: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Original induced-five cut geometry: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Native ten-cycle \
    boundaries, hexagonal-ring classification and terminal recognition remain open."
