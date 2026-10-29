import MettapediaFourColor.HoleComponentSurgeryExample
import Lean.Util.CollectAxioms
open Lean Elab Command FourColor HoleComponentSurgeryExample
run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``oldBatch, []), (``corrections, []), (``targetSwitch, []),
    (``old_batch_length, []), (``corrections_length, []),
    (``exchange_initial, [``FacialHoleExchange.exchange]),
    (``exchange_batch, [``FacialHoleExchange.exchange]),
    (``not_one_correction, []), (``component_roots_are_local, []),
    (``physical_two_correction_obstruction, [``not_one_correction,
      ``exchange_initial, ``exchange_batch, ``oldBatch, ``targetSwitch,
      ``corrections, ``FacialHoleExamples.straight_planar])]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete,
    `FourColor.SkeletonComplete, `FourColor.reducible,
    `FourColor.FacialHoleRoutingExamples,
    `FourColor.FacialHoleExamples.straight5, `FourColor.FacialHoleExamples.straight6,
    `FourColor.FacialHoleExamples.bent5, `FourColor.FacialHoleExamples.bent6,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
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
        throwError m!"Missing actual surgery dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Hole component surgery: {contracts.length} roots; \
    {all.toList.length} declarations; exact physical branching, \
    zero original repair certificates, standard axioms."
