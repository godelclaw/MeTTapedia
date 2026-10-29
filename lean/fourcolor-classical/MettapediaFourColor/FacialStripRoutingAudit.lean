import MettapediaFourColor.FacialStripRoutingExamples
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor
open FacialStripRouting FacialStripRoutingExamples

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``FacialStripRouting.star, [``FacialStarCompletion.covers, ``FacialStarCompletion.pow_degree]),
    (``FacialStripRouting.star_zero, []), (``FacialStripRouting.star_one, []),
    (``Chain.frontier, []), (``Chain.base_edge, []), (``Chain.card, []),
    (``Chain.peeling, [``FacialStripRouting.star, ``FacialStripRouting.star_one, ``Chain.frontier]),
    (``Chain.route, [``Chain.peeling, ``FacialHoleRouting.Peeling.route]),
    (``FacialHoleRouting.Peeling.targets_subset, []),
    (``FacialHoleRouting.Peeling.append, []), (``FacialHoleRouting.Peeling.adjoin, []),
    (``FacialHoleRouting.Peeling.pivot, [``Chain.peeling,
      ``FacialHoleRouting.Peeling.append, ``FacialHoleRouting.Peeling.adjoin]),
    (``Chain.degrees, []),
    (``Chain.frontier_peeling, [``FacialHoleRouting.Peeling.pivot, ``Chain.degrees]),
    (``Chain.route_frontier, [``Chain.frontier_peeling, ``FacialHoleRouting.Peeling.route]),
    (``straightConstruction, []), (``bentConstruction, []),
    (``straight_region, []), (``bent_region, []),
    (``straight_card, [``Chain.card]), (``bent_card, [``Chain.card]),
    (``straight_routes, [``Chain.route, ``straightConstruction,
      ``FacialHoleExamples.straight_planar]),
    (``bent_routes, [``Chain.route, ``bentConstruction,
      ``FacialHoleExamples.bent_planar]),
    (``straight_frontier_routes, [``Chain.route_frontier, ``straightConstruction,
      ``FacialHoleExamples.straight_planar]),
    (``bent_frontier_routes, [``Chain.route_frontier, ``bentConstruction,
      ``FacialHoleExamples.bent_planar])]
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
        throwError m!"Missing actual strip-supply dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Facial strip routing supply: {contracts.length} roots; \
    {all.toList.length} declarations; actual faces and degrees recover complete stars; \
    zero original repair certificates, standard axioms."
