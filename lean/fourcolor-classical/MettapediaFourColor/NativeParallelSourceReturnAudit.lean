import MettapediaFourColor.OriginalSourceReturnFrontier
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [
    ``FourColor.NativeFaceSideTwo.opposite_two,
    ``FourColor.NativeFaceSideTwo.two_or_three,
    ``FourColor.NativeParallelCutSides.shore_split,
    ``FourColor.NativeParallelCutSides.shared,
    ``FourColor.NativeLargeFacialNormalization.supplied,
    ``FourColor.NativeParallelCapGeometry.form,
    ``FourColor.NativeParallelCapGeometry.strict_darts,
    ``FourColor.NativeParallelCapTriangles.degree_count,
    ``FourColor.NativeParallelCapTriangles.complementary_count,
    ``FourColor.NativeParallelCapTriangles.minimum_triangles,
    ``FourColor.NativeUpperSixOddBudget.supplied,
    ``FourColor.NativeParallelCapFrame.seam_upper,
    ``FourColor.NativeParallelCapFrame.frame,
    ``FourColor.NativeParallelFiveSixContinuation.raw_colour,
    ``FourColor.NativeParallelFiveSixContinuation.supplied,
    ``FourColor.NativeParallelFiveSixContinuation.simple_or_colourable,
    ``FourColor.NativeSingleEarSourceReturn.supplied,
    ``FourColor.NativeSourceReturnFrontier.single_closed,
    ``FourColor.NativeSourceReturnFrontier.supplied,
    ``FourColor.NativeSourceReturnFrontier.remaining_cases,
    ``FourColor.OriginalSourceReturnFrontier.supplied]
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
    if root == ``FourColor.NativeParallelFiveSixContinuation.raw_colour then
      for required in [``FourColor.NativeParallelCapGeometry.form,
        ``FourColor.NativeParallelCapGeometry.strict_darts,
        ``FourColor.NativeParallelCapFrame.frame,
        ``FourColor.NativeTwoNormalization.normalize,
        ``FourColor.NativeRotationFacialNormalization.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing actual source-return dependency: {required}"
    if root == ``FourColor.NativeParallelFiveSixContinuation.supplied then
      for required in [``FourColor.NativeParallelCutSides.shore_split,
        ``FourColor.NativeParallelFiveSixContinuation.raw_colour,
        ``FourColor.CliqueSeparatorColouring.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing actual source-return dependency: {required}"
    if root == ``FourColor.NativeParallelCapFrame.seam_upper then
      for required in [``FourColor.NativeParallelCapTriangles.complementary_count,
        ``FourColor.NativeParallelCapTriangles.minimum_triangles,
        ``FourColor.NativeParallelCapTriangles.degree_count] do
        unless seen.contains required do
          throwError m!"Missing actual source-return dependency: {required}"
    if root == ``FourColor.NativeParallelCapFrame.frame then
      for required in [``FourColor.NativeParallelCapFrame.seam_upper,
        ``FourColor.NativeUpperSixOddBudget.supplied] do
        unless seen.contains required do
          throwError m!"Missing actual source-return dependency: {required}"
    if root == ``FourColor.NativeSingleEarSourceReturn.supplied then
      for required in [``FourColor.NativeParallelFiveSixContinuation.simple_or_colourable,
        ``FourColor.NativeSimpleRealization.sphere,
        ``FourColor.NativeSimpleRealization.dartEquiv,
        ``FourColor.NativeThreeStar.reconstruct,
        ``FourColor.NativeThreeStar.dart_count,
        ``FourColor.NativeThreeStar.degree_loss] do
        unless seen.contains required do
          throwError m!"Missing actual source-return dependency: {required}"
    if root == ``FourColor.NativeSourceReturnFrontier.single_closed then
      for required in [``FourColor.NativeSingleEarSourceReturn.supplied] do
        unless seen.contains required do
          throwError m!"Missing actual source-return dependency: {required}"
    if root == ``FourColor.NativeSourceReturnFrontier.supplied then
      for required in [``FourColor.NativeSourceReturnFrontier.single_closed,
        ``FourColor.NativeSingleEarFrontier.supplied] do
        unless seen.contains required do
          throwError m!"Missing actual source-return dependency: {required}"
    if root == ``FourColor.OriginalSourceReturnFrontier.supplied then
      for required in [``FourColor.OriginalWheelSimpleEntry.supplied,
        ``FourColor.NativeSourceReturnFrontier.supplied,
        ``FourColor.OriginalWheelNativeDomain.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing actual original-source dependency: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native parallel-cap source return: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. Literal face-side \
    caps, exact triangular incidences and complete joint reconstruction are \
    consumed. Single-ear cores six/seven return to actual smaller sources \
    or close through native caps. Both strict induction hypotheses remain \
    explicit; saturated continuation and independent source bases are open."
