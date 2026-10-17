import Mettapedia.GraphTheory.FourColor.L0TreeMinimumRigidity
import Lean.Util.CollectAxioms

/-! Audit the unbounded facial-forest rigidity law, its actual whole-component
consumer and its native marked-witness specializations. This proves no
successful-selection or geometric-coverage theorem. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``KempeTreeRegionRigidity.not_all_sectors,[``RotationFaceDual.alpha_adj]),
    (``KempeTreeRegionRigidity.selected_vertex_on_boundary,[``KempeTreeRegionRigidity.not_all_sectors]),
    (``KempeTreeRegionRigidity.boundary_spans,[``KempeTreeRegionRigidity.selected_vertex_on_boundary]),
    (``KempeTreeRegionRigidity.field_unique,[``KempeTreeRegionRigidity.boundary_spans,``KempeBoundaryRigidity.patch_field_unique]),
    (``KempeTreeRegionRigidity.confined_component_meets_boundary,[``KempeTreeRegionRigidity.field_unique]),
    (``L0TreeMinimumRigidity.boundary_spans,[``KempeTreeRegionRigidity.boundary_spans]),
    (``L0TreeMinimumRigidity.rechoice_eq,[``L0TreeMinimumRigidity.boundary_spans,``L0MinimumMarkedRegion.boundary_spanning_rechoice_eq]),
    (``L0TreeMinimumRigidity.confined_component_meets_boundary,[``KempeTreeRegionRigidity.confined_component_meets_boundary])]
  let allowed : List Name := [``propext,``Classical.choice,``Quot.sound]
  let forbidden : List Name := [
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
  logInfo m!"Facial-forest rigidity: {roots.length} roots; {all.toList.length} declarations; \
    standard axioms only. Actual dual acyclicity supplies boundary spanning \
    for any number of selected faces. Fixing the marked component and \
    exterior fixes the complete proper field. Every confined whole current \
    component meets the marked boundary, including closed components and \
    all three colour pairs. The native consumers retain the same full \
    source field and marked region. Forest supply and useful compatible \
    exchange for arbitrary larger minima remain open; no L0 or coverage \
    completion is claimed."
