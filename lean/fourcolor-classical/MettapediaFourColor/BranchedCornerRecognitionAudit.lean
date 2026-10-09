import MettapediaFourColor.BranchedCornerRecognition
import Lean.Util.CollectAxioms

/-! Audit the exact branched representation and its reuse of facial
recognition and strict reduction. No new repair certificate is introduced. -/

open Lean Elab Command FourColor
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``BranchedCornerRecognition.iso, []),
    (``BranchedCornerRecognition.boundary_order, []),
    (``BranchedCornerRecognition.recognized,
      [``BranchedCornerRecognition.iso,
       ``MixedDiamondPatch.Tangle.FaceRecognition.recognized]),
    (``BranchedCornerRecognition.recognized_strict_reduction,
      [``BranchedCornerRecognition.recognized,
       ``MixedDiamondPatch.Tangle.FaceReduction.strict_reduction_of_face_pattern,
       ``MixedDiamondPatch.Tangle.FaceReduction.smaller_class,
       ``MixedDiamondPatch.Tangle.FaceReduction.size_decrease,
       ``DiamondProfileReducibility.repair002])]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden : List Name := [
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly, `FourColor.CompositionalComplete,
    `FourColor.reducible_all, `FourColor.reducible_block_0,
    `FourColor.DiamondSplitRepair.base_001, `FourColor.DiamondSplitRepair.base_002,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `Lean.ofReduceBool, `sorryAx]
  let mut inspected : NameSet := {}
  for (root, required) in roots do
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
  logInfo m!"Branched occurrence reuse: {roots.length} roots; \
    {inspected.toList.length} declarations; exact cyclic patch identification and \
    existing eight-vertex decrease. Stopped-pattern supply remains open."
