import MettapediaFourColor.ClosedFanRetainedHatCarrier
import MettapediaFourColor.ClosedElevenFanRecognition
import Lean.Util.CollectAxioms

/-! Audit of retained-hat fan repair, literal quotients and spherical occurrence geometry. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.ClosedFanRetainedHatPath.append,
    ``FourColor.ClosedFanRetainedHatPath.reconstruct,
    ``FourColor.ClosedFanRetainedHatRepair.reset,
    ``FourColor.ClosedFanRetainedHatRepair.repair,
    ``FourColor.ClosedFanRetainedHatQuotient.exteriorColor,
    ``FourColor.ClosedFanRetainedHatQuotient.reconstruct,
    ``FourColor.ClosedFanRetainedHatQuotient.strict_darts,
    ``FourColor.ClosedFanRetainedHatQuotient.cluster_connected,
    ``FourColor.ClosedFanRetainedHatCarrier.planar_and_faithful,
    ``FourColor.ClosedFanRetainedHatCarrier.smaller_geometry,
    ``FourColor.ClosedFanRetainedHatCarrier.reconstruct,
    ``FourColor.ClosedElevenFanRecognition.injective,
    ``FourColor.ClosedElevenFanRecognition.independent,
    ``FourColor.ClosedElevenFanRecognition.tip_star,
    ``FourColor.ClosedElevenFanRecognition.tip_edge,
    ``FourColor.ClosedElevenFanRecognition.last_edge]
  let geometry := [``FourColor.ClosedFanRetainedHatQuotient.strict_darts,
    ``FourColor.ClosedFanRetainedHatQuotient.cluster_connected,
    ``FourColor.ClosedFanRetainedHatCarrier.planar_and_faithful,
    ``FourColor.ClosedFanRetainedHatCarrier.smaller_geometry,
    ``FourColor.ClosedElevenFanRecognition.injective,
    ``FourColor.ClosedElevenFanRecognition.independent,
    ``FourColor.ClosedElevenFanRecognition.tip_star,
    ``FourColor.ClosedElevenFanRecognition.tip_edge,
    ``FourColor.ClosedElevenFanRecognition.last_edge]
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
    if root == ``FourColor.ClosedFanRetainedHatCarrier.reconstruct then
      for required in [``FourColor.ClosedFanRetainedHatRepair.repair,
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
  logInfo m!"Retained-hat fan: {roots.length} roots, {all.toList.length} declarations. \
    Standard axioms only. One actual singleton exchange suffices at every \
    positive paired width. All complete quotient fields reconstruct complete \
    parent colourings. Native all-five eleven-rim geometry supplies injective \
    ports, independent first hats, both required edges and the whole tip star. \
    The literal carrier has strict actual descent and faithful planar geometry \
    under a connected-complement hypothesis. Full native-model interpretation, \
    complement supply, degree-restricted recursive admission and independent \
    original-source bases remain separate obligations."

#check FourColor.ClosedFanRetainedHatCarrier.reconstruct
#check FourColor.ClosedElevenFanRecognition.tip_star
