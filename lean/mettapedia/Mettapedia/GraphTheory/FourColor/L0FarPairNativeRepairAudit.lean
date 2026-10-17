import Mettapedia.GraphTheory.FourColor.L0FarPairNativeRepair
import Lean.Util.CollectAxioms

/-! Audit the direct far-placement plan, actual native geometry and
literal rim reconstruction. Class-count cancellation and complete Four
Colour results are excluded from these proof dependencies. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``L0FarPairWindow.covers_checked,[]),
    (``L0FarPairWindow.region_conditions,[]),
    (``L0FarPairWindow.literal_extension,[]),
    (``L0FarPairRepair.actual_matching,[]),
    (``L0FarPairRepair.actual_case,[``L0FarPairWindow.covers_checked,``Compositional.BoundaryMatchingEnumeration.exhaustive]),
    (``L0FarPairRepair.prepared_outside,[]),
    (``L0FarPairRepair.reconstructs,[``L0FarPairRepair.actual_case,``L0FarPairWindow.literal_extension,``PortTangleKempeAtomicHistory.History.toAtomic,``L0RimCoclosure.literal_rim]),
    (``L0FarPairTrace.pentagonal_closings,[]),
    (``L0FarPairColours.marked_perimeter,[``L0MarkedPentagonPair.perimeter_active,``L0MarkedPentagonPair.perimeter_adjacent]),
    (``L0FarPairColours.supplied_colours,[``L0FarPairColours.star_of_two]),
    (``L0FarPairSourcePatch.boundary_return,[]),
    (``L0FarPairSourcePatch.occurrence,[]),
    (``L0FarPairSourceNative.outside_noncrossing,[``ComplementaryShoreKempeNoncrossing.physical_mate_noncrossing]),
    (``L0FarPairPath.occurrence,[]),
    (``L0FarPairNativeIso.iso,[]),
    (``L0FarPairNativeIso.iso_boundary,[]),
    (``L0FarPairNativeIso.iso_ordered_word,[``L0FarPairNativeIso.iso_boundary]),
    (``L0FarPairNativeRepair.pulled_local,[]),
    (``L0FarPairNativeRepair.pulled_word,[]),
    (``L0FarPairNativeRepair.repairs,[``L0FarPairRepair.reconstructs,``L0FarPairSourceNative.outside_noncrossing,``L0FarPairNativeIso.iso_ordered_word]),
    (``L0FarPairNativeRepair.clean_marked_pair_rim_repair,[``L0FarPairTrace.pentagonal_closings,``L0FarPairColours.marked_perimeter,``L0FarPairColours.supplied_colours,``L0FarPairNativeRepair.repairs])]
  let allowed : List Name := [``propext,``Classical.choice,``Quot.sound]
  let forbidden : List Name := [`sorryAx,`Lean.ofReduceBool,`FourColor,`MettapediaFourColor,`Mettapedia.GraphTheory.Basic,`Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,`Mettapedia.GraphTheory.FourColor.WheelRepairData,`Mettapedia.GraphTheory.FourColor.ExceptionalRepairData,`Mettapedia.GraphTheory.FourColor.L0WiredCapPolicy,`Mettapedia.GraphTheory.FourColor.L0SignedCountObstruction,`Mettapedia.GraphTheory.FourColor.L0BlueWindowCountData,`Mettapedia.GraphTheory.FourColor.L0BlueWindowSelection,`Mettapedia.GraphTheory.FourColor.PortTangleKempeLocalCount.physical_class_counts,`Mettapedia.GraphTheory.FourColor.PortTangleKempeSewnCount.physical_class_counts,`Mettapedia.GraphTheory.FourColor.PortTangleKempeFiniteCount]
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
  logInfo m!"Direct native far-pair repair: {roots.length} roots; {all.toList.length} declarations; \
    standard axioms only. Fourteen initial matchings select at most two saturated \
    region phases; preparation preserves the entire outside field. Exact source \
    occurrence supplies noncrossing and the original six-port correspondence. \
    The result is a literal rim in the same physical exterior class. No class-count \
    cancellation or complete Four Colour theorem is consumed. Clean-source vertex \
    separation and exposure remain explicit; universal source supply remains open."
