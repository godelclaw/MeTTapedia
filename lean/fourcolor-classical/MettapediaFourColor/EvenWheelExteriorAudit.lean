import MettapediaFourColor.EvenWheelExteriorConsumers
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.RotationStarArc.corner,
    ``FourColor.RotationStarArc.point_injective,
    ``FourColor.RotationStarArc.reachable,
    ``FourColor.ConnectedRegionBoundary.connected,
    ``FourColor.EvenWheelHatPaths.quotient_exterior,
    ``FourColor.EvenWheelHatPaths.free_survives,
    ``FourColor.EvenWheelHatPaths.free_before_hat,
    ``FourColor.EvenWheelHatPaths.free_after_hat,
    ``FourColor.EvenWheelHatPaths.star_first,
    ``FourColor.EvenWheelHatPaths.hat_closing_corner,
    ``FourColor.EvenWheelHatPaths.star_last,
    ``FourColor.EvenWheelHatPaths.star_before_last,
    ``FourColor.EvenWheelHatPaths.interior_survives,
    ``FourColor.EvenWheelHatPaths.free_reachable,
    ``FourColor.EvenWheelExteriorConnected.consecutive_free,
    ``FourColor.EvenWheelExteriorConnected.free_to_free,
    ``FourColor.EvenWheelExteriorConnected.hat_neighbor_to_free,
    ``FourColor.EvenWheelExteriorConnected.erased_cases,
    ``FourColor.EvenWheelExteriorConnected.boundary_to_root,
    ``FourColor.EvenWheelExteriorConnected.ambient_connected,
    ``FourColor.EvenWheelExteriorConnected.connected,
    ``FourColor.EvenWheelExteriorConsumers.six_connected,
    ``FourColor.EvenWheelExteriorConsumers.eight_connected]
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
    if root == ``FourColor.EvenWheelExteriorConsumers.six_connected ||
        root == ``FourColor.EvenWheelExteriorConsumers.eight_connected then
      for needed in [``FourColor.EvenWheelExteriorConnected.connected,
          ``FourColor.ConnectedRegionBoundary.connected,
          ``FourColor.EvenWheelHatPaths.free_reachable,
          ``FourColor.RotationStarArc.reachable,
          ``FourColor.EvenWheelNativeRepair.paired_free,
          ``FourColor.EvenWheelIndependentHats.independent,
          ``FourColor.EvenWheelExteriorConnected.ambient_connected] do
        unless seen.contains needed do
          throwError m!"Missing actual shared path argument in {root}: {needed}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native wheel exterior connectedness: {roots.length} roots; \
    {all.toList.length} declarations."
