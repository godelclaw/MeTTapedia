import MettapediaFourColor.StripHolePreparation
import Lean.Util.CollectAxioms

namespace FourColor.StripHolePreparationAudit

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``FacialStarSeparation.no_crossing,
      [``Mettapedia.GraphTheory.FourColor.PrimalPathSeparation.labels_eq_of_disjoint_walk]),
    (``FiveHolePreparation.Star.restore, [``FiveHolePreparation.Star.cover]),
    (``FiveHolePreparation.Star.input_forms, [``FiveHolePreparation.Star.adjacent]),
    (``FiveHolePreparation.Star.flanks_separated,
      [``FacialStarSeparation.no_crossing, ``GraphSphericalEuler.balance]),
    (``FiveHolePreparation.Star.component_flanks,
      [``FiveHolePreparation.Star.flanks_separated]),
    (``FiveHolePreparation.Star.left,
      [``FiveHolePreparation.Star.component_flanks, ``FiveHolePreparation.Star.restore,
       ``Mettapedia.GraphTheory.FourColor.KempeChainCertificate.Step.switch]),
    (``FiveHolePreparation.Star.right,
      [``FiveHolePreparation.Star.component_flanks, ``FiveHolePreparation.Star.restore,
       ``Mettapedia.GraphTheory.FourColor.KempeChainCertificate.Step.switch]),
    (``FiveHolePreparation.Star.outer,
      [``FiveHolePreparation.Star.component_flanks, ``FiveHolePreparation.Star.right]),
    (``FiveHolePreparation.Star.prepare,
      [``FiveHolePreparation.Star.input_forms, ``FiveHolePreparation.Star.left,
       ``FiveHolePreparation.Star.right, ``FiveHolePreparation.Star.outer]),
    (``FiveHolePreparation.Star.induction_input, [``FiveHolePreparation.Star.prepare]),
    (``StripHolePreparation.star, [``StripHoleSurgeryExample.ambientRotation]),
    (``StripHolePreparation.fromDeleted, [``StripHoleSurgeryExample.partial_le]),
    (``StripHolePreparation.added_fan_edges, [``StripHoleSurgeryExample.smaller]),
    (``StripHolePreparation.sourceHom, [``StripHoleSurgeryExample.source_edges]),
    (``StripHolePreparation.supplied_preparation,
      [``FiveHolePreparation.Star.induction_input, ``StripTriangleInput.supplied,
       ``StripHoleSurgeryExample.ambientPlanar])]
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
  logInfo m!"Geometric preparation, physical histories and joint induction witnesses: {contracts.length} roots; {all.toList.length} declarations."

end FourColor.StripHolePreparationAudit
