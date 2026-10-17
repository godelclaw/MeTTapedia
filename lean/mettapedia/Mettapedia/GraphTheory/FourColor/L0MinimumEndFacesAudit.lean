import Mettapedia.GraphTheory.FourColor.L0MinimumEndFaces
import Lean.Util.CollectAxioms

/-! Audit native whole-class minimum supply and literal facial parity.
No successful exchange or bound on the minimum's size is assumed. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``RotationAlternatingFaceParity.sum_incident_twice,[]),
    (``RotationAlternatingFaceParity.scalar_sum_zero,[``RotationAlternatingFaceParity.sum_incident_twice]),
    (``RotationAlternatingFaceParity.even_pentagons,[``RotationAlternatingFaceParity.scalar_sum_zero,``AlternatingFaceRegionParity.perimeter_parity]),
    (``RotationAlternatingFaceParity.another_pentagon,[``RotationAlternatingFaceParity.even_pentagons]),
    (``L0MinimumEndFaces.other_ports_unmarked,[``L0MinimumMarkedRegion.marked_partner,``SimpleGraph.Coloring.component_changed_of_pointwise_swap]),
    (``L0MinimumEndFaces.reverse_sector,[``OpenTangleInteriorFaces.right_sameCycle]),
    (``L0MinimumEndFaces.boundary_face_membership,[``L0MinimumEndFaces.other_ports_unmarked,``L0MinimumEndFaces.reverse_sector]),
    (``L0MinimumEndFaces.trapped_class_supplies_end_pentagon_minimum,[``L0MinimumMarkedRegion.trapped_class_supplies_minimum,``L0MinimumEndFaces.boundary_face_membership,``L0NativeEndFaces.end_face_sizes]),
    (``L0MinimumEndFaces.trapped_class_supplies_two_pentagon_minimum,[``L0MinimumEndFaces.trapped_class_supplies_end_pentagon_minimum,``RotationAlternatingFaceParity.even_pentagons,``RotationAlternatingFaceParity.another_pentagon]),
    (``L0MinimumEndFaces.pair_root_of_two_faces,[``RotationFaceDual.dart_of_adj]),
    (``L0MinimumEndFaces.trapped_class_supplies_pair_or_larger_minimum,[``L0MinimumEndFaces.trapped_class_supplies_two_pentagon_minimum,``L0MinimumEndFaces.pair_root_of_two_faces])]
  let allowed : List Name := [``propext,``Classical.choice,``Quot.sound]
  let forbidden : List Name := [
    `sorryAx,`Lean.ofReduceBool,`FourColor,`MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData,
    `Mettapedia.GraphTheory.FourColor.L0SignedCountObstruction,
    `Mettapedia.GraphTheory.FourColor.L0WiredCapPolicy,
    `Mettapedia.GraphTheory.FourColor.L0BlueWindowSelection,
    `Mettapedia.GraphTheory.FourColor.L0FarPairNativeRepair,
    `Mettapedia.GraphTheory.FourColor.AlternatingFaceRegionParity.even_pentagons]
  let mut all : NameSet := {}
  for (root,required) in roots do
    let mut seen : NameSet := {}
    let mut todo := [root]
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
        throwError m!"Missing load-bearing dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Native minimum end-face supply: {roots.length} roots; \
    {all.toList.length} declarations; standard axioms only. Permanent \
    avoidance supplies the same actual whole-class minimum, its original \
    end pentagon and a second distinct pentagon. A two-face side gives an \
    actual shared dart and two pentagonal face periods; otherwise at least \
    three faces remain. No successful repair, small minimum, independent \
    colouring choice or complete Four Colour theorem supplies this result. \
    Larger-region exchange and unrestricted L0 remain open."
