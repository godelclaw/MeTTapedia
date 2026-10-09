import MettapediaFourColor.BranchedCornerDiamond
import Lean.Util.CollectAxioms

/-! Audit the exact D0001 reuse. The shared diamond profile remains; original
configuration certificates and complete Four Colour endpoints are excluded.
-/

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``BranchedCornerDiamond.sourceIso, [``NearLinearDiamondData.input0001]),
    (``BranchedCornerDiamond.source_triangle_turns,
      [``NearLinearDiamondData.stars0001]),
    (``BranchedCornerDiamond.source_degrees, []),
    (``BranchedCornerDiamond.source_boundary, []),
    (``BranchedCornerDiamond.sourceField_proper,
      [``Mettapedia.GraphTheory.FourColor.BranchedCornerDual.field_proper]),
    (``BranchedCornerDiamond.sourceField_trace, [``PhysicalKempeBoundary.paletteAdd]),
    (``BranchedCornerDiamond.compatible_repair,
      [``NearLinearDiamondRepair.compatible_repair0001,
       ``DiamondProfileCertificate.repair,
       ``Mettapedia.GraphTheory.FourColor.BranchedCornerDual.restrict_proper])]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden : List Name := [
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly, `FourColor.CompositionalComplete,
    `FourColor.reducible_all, `FourColor.reducible_block_0,
    `FourColor.DiamondSplitRepair.base_001, `FourColor.DiamondSplitRepair.base_002,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `Lean.ofReduceBool, `sorryAx]
  let mut inspected : NameSet := {}
  for (root,required) in roots do
    let mut seen : NameSet := {}
    let mut todo := [root]
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        inspected := inspected.insert name
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    for name in required do
      unless seen.contains name do
        throwError m!"Required dependency {name} is absent from {root}"
    for name in seen.toList do
      if forbidden.any (·.isPrefixOf name) || name.toString.startsWith "FourColor.Bulk.Cfg" ||
          name.toString.startsWith "FourColor.Bulk.Hyb" then
        throwError m!"Forbidden certificate or complete theorem in {root}: {name}"
    for name in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains name do
        throwError m!"Unexpected axiom in {root}: {name}"
  logInfo m!"Branched diamond bridge: {roots.length} roots; \
    {inspected.toList.length} declarations; exact D0001 source and shared repair. \
    Physical exterior closure and histories remain separate."
