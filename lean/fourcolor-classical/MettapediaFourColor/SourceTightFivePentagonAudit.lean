import MettapediaFourColor.SourceTightFivePentagonRegion
import Lean.Util.CollectAxioms

/-! Dependency audit of the tight five-pentagon region dichotomy. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let root := ``FourColor.SourceTightFivePentagonRegion.colourable_or_bound
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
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
    `FourColor.NativeSourceReturnFrontier.SourceSmaller]
  let mut todo := [root]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let name := todo.head!
    todo := todo.tail!
    if !seen.contains name then
      seen := seen.insert name
      if forbidden.any (·.isPrefixOf name) then
        throwError m!"Forbidden dependency: {name}"
      if let some declaration := env.find? name then
        todo := declaration.getUsedConstantsAsSet.toList ++ todo
  for required in [``FourColor.SourceConnectedExteriorDensity.colourable_or_bound,
      ``FourColor.NativeFivePortSourceColouring.colourable_of_cut,
      ``FourColor.SourceRegionInterior.closed,
      ``FourColor.NestedRegionIncidence.count] do
    unless seen.contains required do
      throwError m!"Missing geometric or reconstruction dependency: {required}"
  for axiomName in (← liftCoreM <| collectAxioms root) do
    unless allowed.contains axiomName do
      throwError m!"Unexpected axiom: {axiomName}"
  logInfo m!"Tight five-pentagon region: {seen.toList.length} declarations, \
    standard axioms only; no complete theorem, original certificates, \
    discharging, minimality or recursive colouring premises. The conclusion \
    is a complete source colouring or a twelve-vertex region bound. \
    Supplying its hypotheses for the retained-wheel interior remains open."

#check FourColor.SourceTightFivePentagonRegion.colourable_or_bound
