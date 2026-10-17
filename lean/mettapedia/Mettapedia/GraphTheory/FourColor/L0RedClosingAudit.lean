import Mettapedia.GraphTheory.FourColor.L0RedClosingNative
import Lean.Util.CollectAxioms

/-! Audit the geometric source supplier, current whole components and
literal native rim reconstruction for the red closing-edge branch. -/
open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``L0RedClosingTrace.closings_of_faces,
      [``L0ForcedCapFace.three_edge_arc_forces_hexagon,
       ``L0ForcedCapFace.predecessor_eq_power]),
    (``L0RedClosingColours.marked_perimeter,
      [``L0MarkedPentagonPair.perimeter_active,
       ``L0MarkedPentagonPair.perimeter_adjacent]),
    (``L0RedClosingColours.supplied_closing,
      [``L0RedClosingTrace.closings_of_faces]),
    (``L0RedClosingColours.supplied_colours,
      [``L0RedClosingColours.star_of_two]),
    (``L0RedClosingSeparation.cap_exposed,
      [``PartialCubicDartSeparation.Realization.unpaired_leaves_of_cyclicallyFive]),
    (``L0RedClosingSeparation.vertex_injective,
      [``L0RedClosingSeparation.cap_exposed,
       ``PartialCubicDartSeparation.Realization.separatesWith_sound]),
    (``L0RedClosingPath.path_exposed,
      [``PartialCubicDartSeparation.Realization.unpaired_no_short_path]),
    (``L0RedClosingPath.occurrence,
      [``L0RedClosingPath.path_exposed,
       ``OpenTangleIsomorphism.ofRetainedDarts]),
    (``PartialCubicShoreRegion.region,[]),
    (``L0RedClosingExchange.first_component,
      [``PartialCubicShoreRegion.chain_component,
       ``L0RedClosingExchange.first_region]),
    (``L0RedClosingExchange.second_component,
      [``PartialCubicShoreRegion.chain_component,
       ``L0RedClosingExchange.second_region,
       ``L0RedClosingExchange.first_read]),
    (``L0RedClosingExchange.initial_path_witness,[]),
    (``L0RedClosingExchange.outside_fixed,[]),
    (``L0RedClosingExchange.repairs,
      [``L0RedClosingExchange.first_region,
       ``L0RedClosingExchange.second_region,
       ``L0RedClosingExchange.word_last,
       ``L0RimCoclosure.literal_rim]),
    (``L0RedClosingNative.marked_pair_rim_repair,
      [``L0RedClosingColours.marked_perimeter,
       ``L0RedClosingColours.supplied_closing,
       ``L0RedClosingColours.supplied_colours,
       ``L0RedClosingSeparation.vertex_injective,
       ``L0RedClosingExchange.repairs])]
  let allowed : List Name := [``propext,``Classical.choice,``Quot.sound]
  let forbidden : List Name := [
    `sorryAx,`Lean.ofReduceBool,`FourColor,`MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData,
    `Mettapedia.GraphTheory.FourColor.L0WiredCapPolicy]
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
  logInfo m!"Red closing-edge repair: {roots.length} roots; {all.toList.length} declarations; \
    marked facial geometry supplies the injective trace and exact native path; \
    two whole current components and one shared intermediate field reconstruct the literal rim. \
    Arbitrary outside size; no repair table or complete Four Colour theorem. \
    The blue closing-edge case and universal native classwise supply remain open."
