import Mettapedia.GraphTheory.FourColor.CyclicSixCutLeaf
import Lean.Util.CollectAxioms

/-! Audit of the exact six-to-five boundary update, surviving cycle and
pentagonal-shore classification after removing an induced leaf. -/

open Lean Elab Command Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``CyclicSixCutLeaf.internalEdges_erase, []),
    (``CyclicSixCutLeaf.crossing_erase_add_one,
      [``CyclicSixCutLeaf.internalEdges_erase,
       ``GoertzelV24MinimalTriangleFree.card_crossingEdgeFinset_add_twice_internal_eq_three_mul]),
    (``CyclicSixCutLeaf.cycle_avoids_leaf, []),
    (``CyclicSixCutLeaf.cycle_survives_leaf,
      [``CyclicSixCutLeaf.cycle_avoids_leaf]),
    (``CyclicSixCutLeaf.six_cut_leaf,
      [``CyclicSixCutLeaf.crossing_erase_add_one,
       ``CyclicSixCutLeaf.cycle_survives_leaf,
       ``CyclicFiveBoundary.hasCycle_of_boundary_card_lt_card_add_two,
       ``FiveCutSplice.exactCyclicFiveEdgeCut_has_small_shore_of_vertexMinimalTaitCounterexample,
       ``hasPentagonalCycleShore_of_hasCycleOnSide_of_card_le_five]),
    (``CyclicSixCutLeaf.no_leaf_of_seven_le,
      [``CyclicSixCutLeaf.six_cut_leaf])]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor, `MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData]
  let mut all : NameSet := {}
  for (root, required) in roots do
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
  logInfo m!"Cyclic six-cut leaf: {roots.length} roots; {all.toList.length} declarations; \
    standard axioms only. Removing an actual induced leaf changes boundary six \
    to five and preserves its cycle. Physical minimality classifies the shore \
    as a pentagon plus one leaf. No complete Four Colour theorem, catalogue \
    certificates, successful Kempe selector or bulk repair data is used."
