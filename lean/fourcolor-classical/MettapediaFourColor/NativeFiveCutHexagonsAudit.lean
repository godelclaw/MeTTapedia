import MettapediaFourColor.NativeFiveCutHexagons
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.FivePortInteriorDensity.acyclic_edges_lt_vertices,
    ``FourColor.FivePortInteriorDensity.interior_nonempty,
    ``FourColor.FivePortInteriorDensity.interior_edges_ge_vertices,
    ``FourColor.FivePortInteriorDensity.has_cycle_interior,
    ``FourColor.NativeFiveShorePatch.port_unique,
    ``FourColor.NativeFiveShorePatch.port_count,
    ``FourColor.NativeFiveShorePatch.patch_geometry,
    ``FourColor.NativeFiveCutLength.interior_cycle,
    ``FourColor.NativeFiveCutLength.boundary_lower_ten,
    ``FourColor.NativeFiveCutLength.ten_boundaries,
    ``FourColor.NativeFiveCutHexagons.boundary_sum_le_faces,
    ``FourColor.NativeFiveCutHexagons.hexagonal_faces,
    ``FourColor.NativeFiveCutHexagons.unfilled_hexagonal_boundaries]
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
    if root == ``FourColor.NativeFiveCutHexagons.unfilled_hexagonal_boundaries then
      for required in [``FourColor.NativeFiveShoreFilling.unfilled_large_shores,
        ``FourColor.NativeFiveShorePatch.patch_geometry_of_unique,
        ``FourColor.FivePortInteriorDensity.acyclic_edges_lt_vertices,
        ``FourColor.FivePortInteriorDensity.has_cycle_interior,
        ``Mettapedia.GraphTheory.FourColor.PlanePatchInwardCut.boundary_card_bound,
        ``FourColor.MatchingFiveShoreBridge.boundary_lower,
        ``FourColor.NativeFiveCutLength.ten_boundaries,
        ``FourColor.NativeFiveCutBoundaries.port_budget,
        ``FourColor.NativeFiveCutHexagons.hexagonal_faces] do
        unless seen.contains required do
          throwError m!"Missing actual five-cut consumer dependency: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Original unfilled five-cut geometry: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Both actual \
    shore boundaries have length ten and all five transition faces are hexagonal. \
    Ordered attachments, finite peeling and cylinder recognition remain open."
