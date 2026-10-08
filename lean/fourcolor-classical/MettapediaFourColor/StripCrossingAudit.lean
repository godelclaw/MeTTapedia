import MettapediaFourColor.StripCrossingExample
import Lean.Util.CollectAxioms

namespace FourColor.StripCrossingAudit

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``StripCrossingRepair.rename_injective, []),
    (``StripCrossingRepair.source_checked, []),
    (``StripCrossingRepair.rename_valid, []),
    (``StripCrossingRepair.source_valid,
      [``StripCrossingRepair.source_checked, ``StripCrossingRepair.rename_valid]),
    (``StripCrossingRepair.first_readback, []),
    (``StripCrossingRepair.second_readback, []),
    (``StripCrossingRepair.select,
      [``FacialComponentBoundary.Collar.connection_alternative,
       ``StripCrossingRepair.first_readback, ``StripCrossingRepair.second_readback,
       ``StripCrossingRepair.source_valid]),
    (``StripCrossingReconstruction.smaller_card, []),
    (``StripCrossingReconstruction.ring, []),
    (``StripCrossingReconstruction.reconstruct,
      [``StripCrossingRepair.select, ``StripTriangleBlocking.reconstruct,
       ``StripSpineActual.lift_actual]),
    (``StripCrossingExample.initial_valid, []),
    (``StripCrossingExample.initial_pattern, []),
    (``StripCrossingExample.initial_does_not_extend, [``StripSourceDecision.accepts_correct]),
    (``StripCrossingExample.supplied, [``StripSpineActual.initial]),
    (``StripCrossingExample.restored,
      [``StripCrossingReconstruction.reconstruct, ``StripBoundaryCollar.planar]),
    (``StripCrossingExample.exactly_three_removed, [``StripCrossingReconstruction.smaller_card])]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.CompositionalComplete,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.ResidualSeedRepairData, `FourColor.DiamondProfileData,
    `FourColor.StripSixJointRepair]
  let mut all : NameSet := {}
  for (root, required) in contracts do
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
    for name in required do
      unless seen.contains name do
        throwError m!"Missing semantic dependency in {root}: {name}"
    for name in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains name do
        throwError m!"Unexpected axiom in {root}: {name}"
    logInfo m!"Audited {root}"
  logInfo m!"Crossing strip repair audit: {contracts.length} roots; {all.toList.length} declarations."

end FourColor.StripCrossingAudit
