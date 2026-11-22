import MettapediaFourColor.SingleSixOuterDisk
import Lean.Util.CollectAxioms

/-! Audit of the supplied outer disk and independent alternating fan hats. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.OpenAnnulusPassages.passage_ends_distinct,
    ``FourColor.OpenAnnulusPassages.boundary_injective,
    ``FourColor.SingleSixRimStars.neighbours_five,
    ``FourColor.SingleSixRimStars.neighbours_six,
    ``FourColor.SingleSixOuterRow.boundary_injective,
    ``FourColor.SingleSixOuterExtra.distinct,
    ``FourColor.SingleSixOuterCircuit.injective,
    ``FourColor.SingleSixOuterCircuit.ordinary_incidence,
    ``FourColor.SingleSixOuterCircuit.extra_incidence,
    ``FourColor.SingleSixOuterReturns.advance,
    ``FourColor.SingleSixOuterFaceReturns.returns,
    ``FourColor.SingleSixOuterDisk.cap,
    ``FourColor.SingleSixOuterDisk.boundary_adj,
    ``FourColor.SingleSixOuterDisk.independent_hats]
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
    if root == ``FourColor.SingleSixOuterDisk.independent_hats then
      for required in [``FourColor.SingleSixOuterDisk.boundary_adj,
          ``FourColor.SingleSixOuterExtra.distinct,
          ``FourColor.OpenAnnulusPassages.boundary_injective,
          ``FourColor.InducedDiskRecognition.Reading.cap,
          ``FourColor.SingleDefectDiskChords.boundary_adj_at] do
        unless seen.contains required do
          throwError m!"Missing supplied outer geometry: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Single-six outer geometry: {roots.length} roots, {all.toList.length} declarations. \
    Standard axioms only. Actual spherical stars supply the distinct outer \
    circuit, induced triangular disk and independent alternating hats. \
    No completed colouring theorem, original configuration certificate, \
    discharging, minimality, recursive colouring or fan repair is used. \
    Complete fan modelling and admitted reconstruction remain further obligations."

#check FourColor.SingleSixOuterDisk.cap
#check FourColor.SingleSixOuterDisk.boundary_adj
#check FourColor.SingleSixOuterDisk.independent_hats
