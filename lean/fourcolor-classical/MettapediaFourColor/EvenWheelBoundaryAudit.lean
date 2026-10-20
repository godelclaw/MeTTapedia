import MettapediaFourColor.EvenWheelNativeBoundary
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.EvenWheelBoundaryReading.petal_injective,
    ``FourColor.EvenWheelBoundaryReading.first_turn,
    ``FourColor.EvenWheelBoundaryReading.second_turn,
    ``FourColor.EvenWheelBoundaryReading.last_seam,
    ``FourColor.EvenWheelBoundaryReading.port_card,
    ``FourColor.EvenWheelBoundaryReading.covers_exterior,
    ``FourColor.EvenWheelBoundaryReading.boundary_ne_hub,
    ``FourColor.EvenWheelBoundaryReading.boundary_ne_petal,
    ``FourColor.EvenWheelBoundaryReading.hub_not_adj_boundary,
    ``FourColor.EvenWheelBoundaryReading.next_not_adj_boundary,
    ``FourColor.EvenWheelBoundaryReading.boundary_injective,
    ``FourColor.EvenWheelNativeBoundary.boundary_injective,
    ``FourColor.EvenWheelNativeBoundary.boundary_covers,
    ``FourColor.EvenWheelNativeBoundary.six_boundary,
    ``FourColor.EvenWheelNativeBoundary.eight_boundary]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.P2Replay62,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData, `FourColor.check_reducible_valid,
    `FourColor.check_reducible_valid_num, `FourColor.check_reducible_valid_at]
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
    if root == ``FourColor.EvenWheelNativeBoundary.six_boundary ||
        root == ``FourColor.EvenWheelNativeBoundary.eight_boundary then
      for needed in [``FourColor.EvenWheelBoundaryReading.boundary_injective,
          ``FourColor.MinimalExceptionalEmbedding.triangle_facial,
          ``FourColor.ExceptionalCoreInduced.four_cycle_chord] do
        unless seen.contains needed do
          throwError m!"Missing geometric argument in {root}: {needed}"
    if root == ``FourColor.EvenWheelNativeBoundary.boundary_covers then
      unless seen.contains ``FourColor.EvenWheelBoundaryReading.last_seam do
        throwError "Native boundary coverage must retain the shared seam proof"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Uniform wheel boundary: {roots.length} roots; {all.toList.length} declarations."
