import MettapediaFourColor.FacialHoleRoutingExamples
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor
open FacialHoleRouting FacialHoleRoutingExamples

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``Witness.endpoint_outcome, []), (``Witness.endpoint_mem, []),
    (``Witness.switches_le, []), (``Witness.holes_length, []),
    (``Peeling.card, []),
    (``Peeling.route, [``FacialHoleExchange.five, ``FacialHoleExchange.six]),
    (``straightPeeling, [``straight11, ``FacialHoleExamples.straight5,
      ``FacialHoleExamples.straight6]),
    (``bentPeeling, [``bent12, ``bent13, ``FacialHoleExamples.bent5,
      ``FacialHoleExamples.bent6]),
    (``straight_target_edge, []), (``bent_target_edge, []),
    (``straight_region, []), (``bent_region, []),
    (``straight_card, [``Peeling.card]), (``bent_card, [``Peeling.card]),
    (``straight_routes, [``Peeling.route, ``straightPeeling,
      ``FacialHoleExamples.straight_planar, ``Witness.switches_le]),
    (``bent_routes, [``Peeling.route, ``bentPeeling,
      ``FacialHoleExamples.bent_planar, ``Witness.switches_le])]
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
        throwError m!"Missing physical routing dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Facial hole routing: {contracts.length} roots; \
    {all.toList.length} declarations; actual peelings and whole fields; \
    zero original repair certificates, standard axioms."
