import MettapediaFourColor.BranchedCornerSquareContinuation
import Lean.Util.CollectAxioms

/-! Audit literal square smoothing and its common-witness branched consumer. -/

open Lean Elab Command FourColor
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``GoertzelV24FacialSquareReconstruction.every_smaller_input,
      [``GoertzelV24FacialSquareReconstruction.outsideColour_seam,
       ``GoertzelV24FacialSquareReconstruction.lift_retained_proper,
       ``GoertzelV24FacialSquareReconstruction.lift_lineEdge,
       ``GoertzelV24SquareSeamFiber.isSquareExtension_seamFibre]),
    (``GoertzelV24FacialSquareReconstruction.vertex_count, []),
    (``GoertzelV24FacialSquareReconstruction.strictly_smaller,
      [``GoertzelV24RetainedVertexRotationSplice.card_retainedVertex_lt]),
    (``BranchedCornerSquareContinuation.every_second_input,
      [``GoertzelV24FacialSquareReconstruction.every_smaller_input,
       ``BranchedCornerSourceRepair.every_smaller_input,
       ``PhysicalKempeHistory.reachable_closed,
       ``DiamondProfileCertificate.repair])]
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
  logInfo m!"Square continuation: {roots.length} roots; \
    {inspected.toList.length} declarations; universal specified input, four-vertex descent, \
    complete retained-star readback and one shared intermediate colouring."
