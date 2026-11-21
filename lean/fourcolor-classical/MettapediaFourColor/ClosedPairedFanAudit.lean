import MettapediaFourColor.ClosedElevenFanCarrier
import Lean.Util.CollectAxioms

/-! Audit of uniform closed-fan repair and actual eleven-valent planar carriers. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.ClosedPairedFanPath.path,
    ``FourColor.ClosedPairedFanPath.reconstruct,
    ``FourColor.ClosedPairedFanConstant.repair,
    ``FourColor.ClosedPairedFanRepair.reset_to_free,
    ``FourColor.ClosedPairedFanRepair.repair,
    ``FourColor.ClosedPairedFanQuotient.exteriorColor,
    ``FourColor.ClosedPairedFanQuotient.reconstruct,
    ``FourColor.ClosedPairedFanQuotient.strict_darts,
    ``FourColor.ClosedPairedFanQuotient.cluster_connected,
    ``FourColor.ClosedElevenFanSeparation.separation,
    ``FourColor.ClosedElevenFanCarrier.planar_and_faithful,
    ``FourColor.ClosedElevenFanCarrier.smaller_geometry,
    ``FourColor.ClosedElevenFanCarrier.reconstruct]
  let geometry := [``FourColor.ClosedPairedFanQuotient.strict_darts,
    ``FourColor.ClosedPairedFanQuotient.cluster_connected,
    ``FourColor.ClosedElevenFanSeparation.separation,
    ``FourColor.ClosedElevenFanCarrier.planar_and_faithful,
    ``FourColor.ClosedElevenFanCarrier.smaller_geometry]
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
            [``FourColor.ClosedPairedFanRepair.repair,
              ``FourColor.ClosedPairedFanConstant.repair,
              ``FourColor.ClosedPairedFanPath.reconstruct].contains name then
          throwError m!"Geometry depends on a colouring repair: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.ClosedElevenFanCarrier.reconstruct then
      for required in [``FourColor.ClosedElevenFanSeparation.separation,
          ``FourColor.ClosedPairedFanRepair.repair,
          ``FourColor.ClosedPairedFanRepair.reset_to_free,
          ``FourColor.ClosedPairedFanConstant.repair,
          ``FourColor.ClosedPairedFanPath.reconstruct,
          ``FourColor.SingleClusterCarrier.planar_and_faithful,
          ``FourColor.QuotientDartColoring.coloring,
          ``Mettapedia.GraphTheory.FourColor.KempeChainCertificate.Step.switch] do
        unless seen.contains required do
          throwError m!"Missing native geometry or complete physical reconstruction: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Closed paired fan: {roots.length} roots, {all.toList.length} declarations. \
    Standard axioms only. One whole-component exchange suffices at every width \
    of at least two pairs under the explicit exterior-star and planar-order \
    hypotheses. The eleven-valent source star supplies separation; the actual \
    connected quotient has faithful planar geometry and strict dart descent. \
    Complete smaller-map colourings reconstruct complete parent colourings. \
    Universal native occurrence recognition, degree-restricted recursive admission, \
    the adjacent-end-hat variant and independent original bases remain open."

#check FourColor.ClosedPairedFanRepair.repair
#check FourColor.ClosedElevenFanCarrier.reconstruct
