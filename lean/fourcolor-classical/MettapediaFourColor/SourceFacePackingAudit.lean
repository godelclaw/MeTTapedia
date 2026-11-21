import MettapediaFourColor.SourceFacePacking
import Lean.Util.CollectAxioms

/-! Dependency audit for joint packing on the actual original facial boundary. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.SourceFacePacking.bound_and_cover,
    ``FourColor.SourceFacePacking.independent_bound]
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
    `FourColor.NativeSourceReturnFrontier.SourceSmaller,
    `FourColor.NativeTwoSeamContinuation.Smaller,
    `FourColor.SourceRegionDensity.colourable_or_bound,
    `FourColor.NativeFivePortSourceColouring.colourable_of_cut,
    `FourColor.NativeSevenOdd.colourable]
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
          throwError m!"Forbidden dependency in {root}: {name}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    for required in [``FourColor.SourceFaceFrontier.mixed_mem,
        ``FourColor.SourceFaceFrontier.exits_card] do
      unless seen.contains required do
        throwError m!"Missing actual original facial boundary: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Joint original boundary packing: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Every independent \
    mixed original vertex requires two distinct actual cut edges. At equality \
    every cut edge touches the selected set. This is a geometric packing law; \
    source-ear occurrence supply and the remaining colouring consumers are separate."

#check FourColor.SourceFacePacking.bound_and_cover
