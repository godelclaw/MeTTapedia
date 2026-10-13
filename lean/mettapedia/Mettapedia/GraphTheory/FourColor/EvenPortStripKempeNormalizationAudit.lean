import Mettapedia.GraphTheory.FourColor.EvenPortStripKempeNormalization
import Lean.Util.CollectAxioms

/-! Audit uniform even-strip normalization and its literal L0 consumer.
No general occurrence supply or fullerene coverage is asserted. -/

open Lean Elab Command Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let roots : List (Name × List Name) := [
    (``EvenPortStripKempeNormalization.marked_path_iff, []),
    (``EvenPortStripKempeNormalization.phase_region,
      [``EvenPortStripKempeNormalization.marked_path_iff]),
    (``EvenPortStripKempeNormalization.phase_history,
      [``EvenPortStripKempeNormalization.phase_region]),
    (``EvenPortStripKempeNormalization.phase_retains_exterior, []),
    (``PortTangleKempeRestriction.selected_iff_component_union, []),
    (``EvenPortStripKempeNormalization.normalize,
      [``EvenPortStripKempeNormalization.phase_history,
       ``EvenPortStripKempeNormalization.phase_retains_exterior,
       ``PortTangleKempeHistory.History.trans]),
    (``EvenPortStripKempeNormalization.equal_end_colors,
      [``GoertzelV24PortTangleCutParity.sum_boundaryWord_eq_zero]),
    (``EvenPortStripKempeNormalization.normalize_cubic,
      [``EvenPortStripKempeNormalization.normalize,
       ``EvenPortStripKempeNormalization.equal_end_colors]),
    (``EvenPortStripKempeNormalization.rimColouring_proper, []),
    (``EvenPortStripKempeNormalization.closingRimColouring_proper,
      [``EvenPortStripKempeNormalization.rimColouring_proper]),
    (``EvenPortStripKempeNormalization.l0_reconstruction,
      [``EvenPortStripKempeNormalization.normalize_cubic,
       ``EvenPortStripKempeNormalization.closingRimColouring_proper,
       ``GoertzelV24PortTangleGluing.isProper_of_restricts]),
    (``EvenPortStripKempeNormalization.l0_from_smaller,
      [``EvenPortStripKempeNormalization.l0_reconstruction])]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor, `MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.SourceReconstructionClassical,
    `Mettapedia.GraphTheory.FourColor.L0SignedCountObstruction]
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
        throwError m!"Missing reconstruction dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Even-strip normalization: {roots.length} roots; \
    {all.toList.length} declarations; arbitrary even width, full retained \
    exterior, cut parity and literal L0 reconstruction. General coverage \
    is not asserted."
