import Mettapedia.GraphTheory.FourColor.L0BlueWindowSelection
import Lean.Util.CollectAxioms

/-! Audit the physical blue-window class-count selection theorem.
The exterior size is unrestricted. Nine-contact noncrossing and the
literal sewn occurrence remain explicit hypotheses; no universal native
occurrence or complete L₀ selection is asserted. -/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``PortTangleKempeClassCounting.connected_switch_iff,[]),
    (``PortTangleKempeClassCounting.switch_twice,[]),
    (``PortTangleKempeClassCounting.mate_switch,
      [``PortTangleKempeClassCounting.connected_switch_iff]),
    (``PortTangleKempeClassCounting.boundary_selection_after,
      [``PortTangleKempeClassCounting.connected_switch_iff]),
    (``PortTangleKempeClassCounting.mate_global,
      [``PortTangleKempeClassCounting.global_connected_iff]),
    (``PortTangleKempeSewnCount.physical_class_counts,
      [``PortTangleKempeSewnCount.physicalClassEquiv,
       ``PortTangleKempeSewnCount.twice_joined]),
    (``PortTangleKempeLocalCount.physical_class_counts,
      [``PortTangleKempeLocalCount.physicalClassEquiv]),
    (``PortTangleKempePaletteCount.physical_class_counts,
      [``PortTangleKempeClassCounting.mate_global,
       ``PortTangleKempePaletteCount.physicalClassEquiv]),
    (``Compositional.BoundaryMatchingEnumeration.exhaustive,[]),
    (``Compositional.FiniteObservationCount.partition,[]),
    (``Compositional.FiniteCountCancellation.vanishes,[]),
    (``L0BlueCountCertificate.exact_cancellation,[]),
    (``L0BlueCountCertificate.blue_mass_zero,
      [``Compositional.FiniteCountCancellation.vanishes,
       ``L0BlueCountCertificate.exact_cancellation]),
    (``L0BlueCountRows.rows_valid,[]),
    (``L0BluePhysicalCounts.fibreEquiv,[]),
    (``L0BluePhysicalCounts.actual_matching,[]),
    (``L0BluePhysicalCounts.matching_candidate,
      [``Compositional.BoundaryMatchingEnumeration.exhaustive]),
    (``L0BluePhysicalCounts.partition_row,
      [``Compositional.FiniteObservationCount.partition,
       ``L0BluePhysicalCounts.fibreEquiv,
       ``L0BluePhysicalCounts.partition_coverage]),
    (``L0BlueCountExchangeLaws.inside_equal,
      [``PortTangleKempeLocalCount.physical_class_counts,
       ``PortTangleKempePaletteCount.physical_class_counts]),
    (``L0BlueCountExchangeLaws.outside_equal,
      [``PortTangleKempeSewnCount.physical_class_counts,
       ``PortTangleKempePaletteCount.physical_class_counts]),
    (``L0BlueCountExchangeLaws.inside_zero,
      [``L0BlueCountExchangeLaws.finishing_impossible,
       ``PortTangleKempeLocalCount.mapCell]),
    (``L0BlueCountExchangeLaws.outside_zero,
      [``L0BlueCountExchangeLaws.finishing_impossible,
       ``PortTangleKempeSewnCount.next]),
    (``L0BlueWindowSelection.row_balance,
      [``L0BlueCountRows.rows_valid,
       ``L0BluePhysicalCounts.partition_row,
       ``L0BlueCountExchangeLaws.inside_equal,
       ``L0BlueCountExchangeLaws.outside_equal,
       ``L0BlueCountExchangeLaws.inside_zero,
       ``L0BlueCountExchangeLaws.outside_zero]),
    (``L0BlueWindowSelection.all_balances,
      [``L0BlueWindowSelection.row_balance]),
    (``L0BlueWindowSelection.reachable_ready,
      [``L0BlueCountCertificate.blue_mass_zero,
       ``L0BlueWindowSelection.all_balances,
       ``L0BluePhysicalCounts.initial_positive])]
  let allowed : List Name := [``propext,``Classical.choice,``Quot.sound]
  let forbidden : List Name := [
    `sorryAx,`Lean.ofReduceBool,`FourColor,`MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData,
    `Mettapedia.GraphTheory.FourColor.L0WiredCapPolicy,
    `Mettapedia.GraphTheory.FourColor.L0SignedCountObstruction,
    `Mettapedia.GraphTheory.FourColor.L0BlueClosingPreparation]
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
  logInfo m!"Blue-window class selection: {roots.length} roots; {all.toList.length} declarations; \
    standard axioms only. Counts partition one actual physical class. Local, sewn and \
    common-palette exchanges are genuine fibre bijections with compatible complete fields. \
    All102local descriptions and exact nonnegative cancellation are kernel checked. \
    Every proper blue input in the stated nine-contact sewn class reaches Ready. \
    No complete Four Colour theorem, repair table or future successful field is consumed. \
    Native factorisation, returning contacts and universal L0 coverage remain separate."
