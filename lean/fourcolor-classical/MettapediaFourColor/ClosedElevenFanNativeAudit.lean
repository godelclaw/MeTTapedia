import MettapediaFourColor.ClosedElevenFanNative
import Lean.Util.CollectAxioms

/-! Audit of the exact eleven-fan source, supplied exterior and complete source reconstruction. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.ClosedElevenFanModel.evaluate_injective,
    ``FourColor.ClosedElevenFanModel.evaluate_surjective,
    ``FourColor.ClosedElevenFanModel.petal_exterior,
    ``FourColor.ClosedElevenFanModel.iso,
    ``FourColor.ClosedElevenFanConnected.hat_cover,
    ``FourColor.ClosedElevenFanConnected.hat_paths,
    ``FourColor.ClosedElevenFanConnected.port_to_root,
    ``FourColor.ClosedElevenFanConnected.connected,
    ``FourColor.ClosedElevenFanNative.triangular,
    ``FourColor.ClosedElevenFanNative.spherical,
    ``FourColor.ClosedElevenFanNative.middle,
    ``FourColor.ClosedElevenFanNative.connected,
    ``FourColor.ClosedElevenFanNative.smaller_geometry,
    ``FourColor.ClosedElevenFanNative.reconstruct]
  let geometry := roots.filter (· != ``FourColor.ClosedElevenFanNative.reconstruct)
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
        if geometry.contains root &&
            [``FourColor.ClosedFanRetainedHatRepair.repair,
              ``FourColor.ClosedFanRetainedHatRepair.reset,
              ``FourColor.ClosedFanRetainedHatPath.reconstruct].contains name then
          throwError m!"Geometry depends on a colouring repair: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.ClosedElevenFanNative.reconstruct then
      for required in [``FourColor.ClosedElevenFanModel.iso,
          ``FourColor.ClosedElevenFanNative.connected,
          ``FourColor.ClosedFanRetainedHatCarrier.reconstruct,
          ``FourColor.ClosedFanRetainedHatRepair.repair,
          ``FourColor.ClosedFanRetainedHatRepair.reset,
          ``FourColor.ClosedFanRetainedHatPath.reconstruct,
          ``FourColor.FanDominoRepair.reconstruct,
          ``FourColor.SingleClusterCarrier.planar_and_faithful,
          ``FourColor.QuotientDartColoring.coloring,
          ``Mettapedia.GraphTheory.FourColor.KempeChainCertificate.Step.switch] do
        unless seen.contains required do
          throwError m!"Missing complete physical reconstruction: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Actual eleven-fan: {roots.length} roots, {all.toList.length} declarations. \
    Standard axioms only. The entire source graph is the literal model, with \
    its actual spherical rotation. Geometry supplies the connected complement, \
    independent selected hats and complete tip star. Every complete colouring \
    of the faithful planar smaller carrier reconstructs the whole original \
    source after at most one actual singleton exchange. Degree-restricted \
    child admission, both full recursive interfaces and independent original \
    small bases remain open."

#check FourColor.ClosedElevenFanNative.smaller_geometry
#check FourColor.ClosedElevenFanNative.reconstruct
