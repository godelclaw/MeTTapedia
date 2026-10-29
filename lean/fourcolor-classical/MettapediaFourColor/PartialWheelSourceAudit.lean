import MettapediaFourColor.PartialWheelSourceObstruction
import Lean.Util.CollectAxioms
open Lean Elab Command FourColor PartialWheelSourceObstruction
run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``target_planar, []), (``source_planar, []),
    (``target_connected, []), (``source_connected, []),
    (``target_triangular, []), (``source_triangular, []),
    (``image_surjective, []), (``exact_quotient, []), (``quotient_subgraph, []),
    (``collapsed_cluster, []), (``hats_independent, []),
    (``actual_core_degrees, []), (``other_rim_degrees, []), (``consecutive_petals, []),
    (``fibres_connected, [``cluster_connected]), (``strict_dart_descent, []),
    (``sourceColouring, []), (``targetColouring, []), (``quotientColouring, []),
    (``source_forces_ports, []), (``target_separates_ports, []),
    (``hats_cannot_be_monochromatic, [``target_separates_ports]),
    (``no_quotient_reconstruction, [``quotient_forces_ports, ``target_separates_ports]),
    (``no_exterior_preserving_reconstruction, [``source_forces_ports]),
    (``physical_obstruction, [``source_planar, ``target_planar,
      ``no_exterior_preserving_reconstruction]),
    (``physical_quotient_obstruction, [``exact_quotient, ``fibres_connected,
      ``actual_core_degrees, ``other_rim_degrees, ``no_quotient_reconstruction,
      ``source_planar, ``target_planar])]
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
        throwError m!"Missing actual partial-wheel dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Partial-wheel source obstruction: {contracts.length} roots; \
    {all.toList.length} declarations; exact native quotient; \
    universal source-colouring failure; zero original certificates, standard axioms."
