import MettapediaFourColor.ReferenceP2EvenEnd
import Lean.Util.CollectAxioms

/-! Audit of the actual reference occurrence, with no original repair root. -/

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let roots := [``ReferenceP2EvenEnd.boundary_return,
    ``ReferenceP2EvenEnd.end_period_from_four, ``ReferenceP2EvenEnd.quadrilateral_end_occurrence,
    ``ReferenceP2EvenEnd.no_single_quadrilateral]
  let closure := P2Replay62.dependencyGraph env roots
  let forbidden := [`FourColor.P2Conditional.P2Law, `FourColor.P2Conditional.no_adjacent,
    `FourColor.fourColorTheorem, `FourColor.fourColorTheorem_of_checks,
    `FourColor.reducibility, `FourColor.reducible_all, `FourColor.Bulk,
    `FourColor.P2Replay62.fourColorTheorem_of_P2, `FourColor.P2ConditionalCatalogue,
    `FourColor.redpartSound_theRedpart, `FourColor.theRedpart,
    `sorryAx, `Lean.ofReduceBool,
    `Mettapedia.GraphTheory.FourColor.L0EvenEndRepair.physical_repair,
    `Mettapedia.GraphTheory.FourColor.ComplementaryShoreKempeNoncrossing.physical_mate_noncrossing,
    `Mettapedia.GraphTheory.FourColor.WheelRepairData,
    `Mettapedia.GraphTheory.FourColor.ExceptionalRepairData,
    `Mettapedia.GraphTheory.FourColor.L0WiredCapData]
  for (name, _) in closure.toList do
    if forbidden.any (·.isPrefixOf name) ||
        name.toString.startsWith "FourColor.reducible_block_" then
      throwError m!"Forbidden end-geometry dependency {name}"
  for required in [``Mettapedia.GraphTheory.FourColor.L0ConnectedBoundary.reversed_return,
      ``Mettapedia.GraphTheory.FourColor.L0QuadrilateralEndGeometry.actual_occurrence,
      ``Mettapedia.GraphTheory.FourColor.L0QuadrilateralEndFinish.single_face_reconstructs,
      ``Mettapedia.GraphTheory.FourColor.L0WiredEvenEndRepair.physical_repair,
      ``Mettapedia.GraphTheory.FourColor.PartialPortKempeRoutes.noncrossing,
      ``ReferenceP2Structural.expanded_internal_six] do
    unless closure.contains required do
      throwError m!"Missing end-geometry dependency {required}"
  for root in roots do
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Reference P2 alternating-end geometry: {roots.length} roots; \
    {closure.size} declarations; standard axioms only; no original \
    configuration repairs or complete Four Colour theorem. A reduced \
    quadrilateral end supplies the exact embedded eleven-vertex patch. \
    A single marked quadrilateral face reconstructs a colouring and is \
    excluded in the actual reference counterexample. Longer single-face \
    ends and general finish-or-strict-descent remain open."
