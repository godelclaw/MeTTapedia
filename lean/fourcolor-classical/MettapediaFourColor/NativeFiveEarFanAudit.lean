import MettapediaFourColor.NativeFiveEarFanLink
import Lean.Util.CollectAxioms

/-! Dependency audit of simultaneous five-ear geometry and its exact admission failure. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.NativeFiveEarFanGeometry.core_degree,
    ``FourColor.NativeFiveEarFanGeometry.simple,
    ``FourColor.NativeFiveEarFanGeometry.lifted_injective,
    ``FourColor.NativeFiveEarFanGeometry.lifted_adjacent,
    ``FourColor.NativeFiveEarFanGeometry.lifted_five,
    ``FourColor.NativeFiveEarFanGeometry.ten_neighbours,
    ``FourColor.NativeFiveEarFanGeometry.odd_exact,
    ``FourColor.NativeFiveEarFanGeometry.no_eight_odd_marker,
    ``FourColor.NativeFiveEarFanGeometry.supplied,
    ``FourColor.NativeFiveEarFanLink.supplied]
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
    `FourColor.NativeSixOdd.Smaller, `FourColor.NativeSevenOdd.Smaller,
    `FourColor.NativeEightOdd,
    `FourColor.NativeFivePortSourceColouring]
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
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.NativeFiveEarFanGeometry.supplied then
      for required in [``FourColor.NativeEarBatch.supplied,
          ``FourColor.NativeEarBatch.Form.reconstruct,
          ``FourColor.NativeEarBatch.Form.dart_count,
          ``FourColor.NativeFiveEarFanGeometry.lifted_injective,
          ``FourColor.NativeFiveEarFanGeometry.lifted_five,
          ``FourColor.NativeFiveEarFanGeometry.no_eight_odd_marker] do
        unless seen.contains required do
          throwError m!"Missing joint geometry, reconstruction or admission check: {required}"
    if root == ``FourColor.NativeFiveEarFanLink.supplied then
      for required in [``FourColor.NativeSimpleRealization.dartEquiv,
          ``FourColor.NativeSimpleRealization.sphere,
          ``FourColor.NativeFiveEarFanGeometry.ten_neighbours,
          ``FourColor.WheelNeighborhood.covers] do
        unless seen.contains required do
          throwError m!"Missing actual cyclic-link recognition: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Five-ear fan geometry: {roots.length} roots, {all.toList.length} declarations. \
    Standard axioms only. The actual simultaneous deletion supplies ten distinct \
    consecutive five-valent neighbours of an eleven-valent core, retains complete reconstruction, \
    and deletes thirty actual darts. Seventeen odd noncore vertices rule out direct \
    eight-odd admission at every marker. No complete theorem, classical certificates, \
    minimality or external recursive colouring premise. Fan repair remains open."

#check FourColor.NativeFiveEarFanGeometry.supplied
#check FourColor.NativeFiveEarFanGeometry.no_eight_odd_marker
#check FourColor.NativeFiveEarFanLink.supplied
