import MettapediaFourColor.FacialHoleExamples
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``FacialHoleMobility.five, [``FacialComponentBoundary.Collar.connection_alternative]),
    (``FacialHoleMobility.six, [``FacialComponentBoundary.Collar.connection_alternative]),
    (``FacialHoleExchange.exchange, []),
    (``FacialHoleExchange.exchange_hole, [``FacialHoleExchange.exchange]),
    (``FacialHoleExchange.exchange_retains, [``FacialHoleExchange.exchange]),
    (``FacialHoleExchange.five, [``FacialHoleMobility.five,
      ``FacialHoleExchange.Star.restore, ``FacialHoleExchange.exchange]),
    (``FacialHoleExchange.six, [``FacialHoleMobility.six,
      ``FacialHoleExchange.Star.restore, ``FacialHoleExchange.exchange]),
    (``FacialHoleExamples.straight5_moves, [``FacialHoleExchange.five,
      ``FacialHoleExamples.straight_planar, ``FacialHoleExamples.straight_triangular]),
    (``FacialHoleExamples.straight6_moves, [``FacialHoleExchange.six,
      ``FacialHoleExamples.straight_planar, ``FacialHoleExamples.straight_triangular]),
    (``FacialHoleExamples.bent5_moves, [``FacialHoleExchange.five,
      ``FacialHoleExamples.bent_planar, ``FacialHoleExamples.bent_triangular]),
    (``FacialHoleExamples.bent6_moves, [``FacialHoleExchange.six,
      ``FacialHoleExamples.bent_planar, ``FacialHoleExamples.bent_triangular]),
    (``FacialHoleExamples.straight_profile, []),
    (``FacialHoleExamples.bent_profile, []),
    (``FacialHoleExamples.straight5_targets, []),
    (``FacialHoleExamples.straight6_targets, []),
    (``FacialHoleExamples.bent5_targets, []),
    (``FacialHoleExamples.bent6_targets, [])]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete,
    `FourColor.SkeletonComplete, `FourColor.reducible,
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
        throwError m!"Missing joint hole dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Facial hole mobility: {contracts.length} roots; {all.toList.length} declarations; \
    actual complementary components and shared fields, zero original repair certificates, \
    standard axioms."
