import MettapediaFourColor.NativeFiveEarChordlessLink
import Lean.Util.CollectAxioms

/-! Audit of single-defect boundary geometry and the actual five-ear link consumer. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.DiskBoundaryChordInterval.interior_position_at,
    ``FourColor.DiskBoundaryChordInterval.ordered,
    ``FourColor.DiskBoundaryChordInterval.boundary_edges,
    ``FourColor.SingleDefectDiskChords.first_not_boundary,
    ``FourColor.SingleDefectDiskChords.last_not_boundary,
    ``FourColor.SingleDefectDiskChords.boundary_middle,
    ``FourColor.SingleDefectDiskChords.zero_boundary_edges,
    ``FourColor.SingleDefectDiskChords.boundary_adj,
    ``FourColor.SingleDefectDiskChords.boundary_adj_at,
    ``FourColor.SingleSixRimGeometry.supplied_at,
    ``FourColor.NativeFiveEarChordlessLink.supplied]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Bulk, `FourColor.Present, `FourColor.Reduce,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.GraphBackedVertexMinimalTaitCounterexample,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all,
    `FourColor.NativeTwoSeamContinuation.Smaller,
    `FourColor.NativeSourceReturnFrontier.SourceSmaller,
    `FourColor.ClosedPairedFanRepair.repair,
    `FourColor.ClosedFanRetainedHatRepair.repair]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
    unless env.contains root do throwError m!"Missing theorem: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden geometric dependency in {root}: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.NativeFiveEarChordlessLink.supplied then
      for required in [``FourColor.SingleDefectDiskChords.boundary_adj_at,
          ``FourColor.DiskBoundaryChordInterval.ordered,
          ``FourColor.PuncturedStarGeometry.cap,
          ``FourColor.NativeFiveEarFanLink.supplied,
          ``FourColor.NativeSimpleRealization.degree] do
        unless seen.contains required do
          throwError m!"Missing actual link geometry: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Single-six rim: {roots.length} roots, {all.toList.length} declarations. \
    Standard axioms only. Every source and boundary is actual geometry. \
    No completed colouring theorem, original configuration certificate, \
    discharging, minimality, recursive colouring or fan repair is used. \
    The actual five-ear child has a chordless eleven-link including its \
    possible six-valent exception. Outer-port supply and admitted fan \
    reconstruction in that branch remain open."

#check FourColor.SingleDefectDiskChords.boundary_adj_at
#check FourColor.SingleSixRimGeometry.supplied_at
#check FourColor.NativeFiveEarChordlessLink.supplied
