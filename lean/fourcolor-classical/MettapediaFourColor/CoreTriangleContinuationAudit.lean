import MettapediaFourColor.OriginalEarTriangleContinuation
import Lean.Util.CollectAxioms

/-! Dependency audit for actual two-pentagon triangle-cap continuation. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let geometricRoots := [``FourColor.TriangleShoreDegree.seam_degree,
    ``FourColor.CoreTriangleCapGeometry.geometry,
    ``FourColor.CoreTriangleCapGeometry.minimum,
    ``FourColor.CoreTriangleCapGeometry.five_inside,
    ``FourColor.CoreTriangleJointBudget.joint,
    ``FourColor.CoreTriangleJointBudget.cap_budget,
    ``FourColor.CoreTriangleCapAdmission.supplied,
    ``FourColor.NativeEarTriangleContinuation.core_degree,
    ``FourColor.NativeEarTriangleContinuation.odd_budget]
  let roots := geometricRoots ++ [``FourColor.CoreTriangleContinuation.cap_colour,
    ``FourColor.CoreTriangleContinuation.colourable,
    ``FourColor.NativeEarTriangleContinuation.colourable,
    ``FourColor.OriginalEarTriangleContinuation.colourable]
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
    `FourColor.NativeSourceReturnFrontier.SourceSmaller]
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
        if geometricRoots.contains root &&
            (`FourColor.NativeTwoSeamContinuation.Smaller).isPrefixOf name then
          throwError m!"Recursive input in geometric supply {root}: {name}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.OriginalEarTriangleContinuation.colourable then
      for required in [``FourColor.NativeEarTriangleContinuation.colourable,
          ``FourColor.NativeEarBatch.Form.reconstruct,
          ``FourColor.CoreTriangleCapAdmission.supplied,
          ``FourColor.TriangleShoreDegree.seam_degree,
          ``FourColor.CoreTriangleJointBudget.cap_budget,
          ``FourColor.NativeTriangleInteriorCurvature.five_inside,
          ``FourColor.IntrinsicSphericalAssembly.reconstruct,
          ``FourColor.OriginalWheelNativeDomain.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing actual joint source reconstruction in {root}: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Actual triangle continuation: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. The actual \
    split supplies both spherical cap geometries, low neighbours, twelve-odd \
    admission and strict dart descent. One palette alignment reconstructs \
    the post-ear map, then the native parent and its original wheel source. \
    Native strict induction remains explicit. Universal split occurrence, \
    no-cut continuation, source/native induction and independent small \
    original bases remain open. No certificate removals are claimed."
