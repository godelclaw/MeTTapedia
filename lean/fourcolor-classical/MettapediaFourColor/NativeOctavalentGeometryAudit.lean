import MettapediaFourColor.NativeTightEightCutGeometry
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [
    ``FourColor.NativeCubicBalancedCuts.inner_lower,
    ``FourColor.NativeCubicBalancedCuts.patches,
    ``FourColor.NativeCubicBalancedCuts.no_small_cut,
    ``FourColor.NativeCubicBalancedCuts.cyclic_five,
    ``FourColor.NativeDualFaceVertices.nativeFaces,
    ``FourColor.NativeDualFaceVertices.faces,
    ``FourColor.NativeDualFaceVertices.value,
    ``FourColor.NativeDualFaceVertices.opposite_value,
    ``FourColor.NativeDualFaceVertices.adjacent,
    ``FourColor.NativeDualFaceVertices.length,
    ``FourColor.NativeDualFaceVertices.opposite_injective,
    ``FourColor.NativeOctavalentCutBalance.minimum,
    ``FourColor.NativeOctavalentCutBalance.perimeter,
    ``FourColor.NativeOctavalentCutBalance.cyclic_five,
    ``FourColor.NativeTriangleFace.three_cycle_face_of_cyclic_five,
    ``FourColor.NativeFaceCorners.triangle_facial_of_cyclic_five,
    ``FourColor.NativeFourCycleChord.four_cycle_chord_of_cyclic_five,
    ``FourColor.NativeTightEightCutGeometry.profile,
    ``FourColor.NativeTightEightCutGeometry.cyclic_five,
    ``FourColor.NativeTightEightCutGeometry.triangle_facial,
    ``FourColor.NativeTightEightCutGeometry.four_cycle_chord,
    ``FourColor.NativeTightEightCutGeometry.supplied]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.NativeCoreCurvature.supplied_low,
    `FourColor.CoreFringeCurvature.supplied_low,
    `FourColor.CoreFringeCurvature.spherical_supplier,
    `FourColor.Bulk, `FourColor.Present, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.P2Replay62, `FourColor.WheelComplete,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData, `FourColor.NativePentacapReduction,
    `FourColor.check_reducible_valid, `FourColor.check_reducible_valid_num,
    `FourColor.check_reducible_valid_at,
    `FourColor.Hypermap.MinimalCounterExample, `FourColor.MinimalExceptionalEmbedding,
    `FourColor.ReferenceEvenWheelExclusion, `FourColor.ReferenceSixStarSupply,
    `Mettapedia.GraphTheory.FourColor.L0TwoFaceMinimumRepair,
    `Mettapedia.GraphTheory.FourColor.L0NativeTwoFaceRepair,
    (Name.str `Mettapedia.GraphTheory.FourColor.GoertzelV24TwoEdgeCutMinimality
      "GraphBackedVertexMinimalTaitCounterexample")]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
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
    if root == ``FourColor.NativeOctavalentCutBalance.cyclic_five then
      for required in [``FourColor.NativeDualFaceVertices.adjacent,
        ``FourColor.NativeDualFaceVertices.opposite_injective,
        ``FourColor.NativeDualFaceVertices.length,
        ``FourColor.NativeCubicBalancedCuts.no_small_cut,
        ``Mettapedia.GraphTheory.FourColor.PlanePatchInwardCut.smaller_cut] do
        unless seen.contains required do
          throwError m!"Missing actual compensated-cut dependency: {required}"
    if root == ``FourColor.NativeTightEightCutGeometry.supplied then
      for required in [``FourColor.NativeEarBatch.supplied,
        ``FourColor.NativeSimpleEarBatch.tight,
        ``FourColor.NativeSimpleRealization.sphere,
        ``FourColor.NativeOctavalentCutBalance.cyclic_five,
        ``FourColor.NativeEarBatch.strict] do
        unless seen.contains required do
          throwError m!"Missing actual four-ear source dependency: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Compensated native short-cut geometry: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. The actual \
    four-ear deletion supplies a simple spherical source with cyclic-five \
    dual connectivity, facial triangles and chorded four-cycles. \
    Full matched-wheel recognition and complete continuation remain open."
