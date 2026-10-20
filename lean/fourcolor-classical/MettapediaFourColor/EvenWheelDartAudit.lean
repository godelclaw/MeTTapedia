import MettapediaFourColor.EvenWheelDartCarrier
import MettapediaFourColor.EulerFaithfulQuotient
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.TriangleFaceRestriction.permutation,
    ``FourColor.TriangleFaceRestriction.period_le_three,
    ``FourColor.TriangleFaceRestriction.map_plain,
    ``FourColor.TriangleFaceRestriction.map_dual_precubic,
    ``FourColor.TriangleFaceRestriction.node_step_of_kept,
    ``FourColor.TriangleFaceRestriction.node_label,
    ``FourColor.TriangleFaceRestriction.map_loopless,
    ``FourColor.QuotientDartGeometry.plain,
    ``FourColor.QuotientDartGeometry.dual_precubic,
    ``FourColor.QuotientDartGeometry.label_node,
    ``FourColor.QuotientDartGeometry.loopless,
    ``FourColor.QuotientDartGeometry.realizes_adjacency,
    ``FourColor.QuotientDartGeometry.strict_darts,
    ``FourColor.EvenWheelDartCarrier.local_geometry,
    ``FourColor.EvenWheelDartCarrier.quotient_hub,
    ``FourColor.EvenWheelDartCarrier.quotient_petal,
    ``FourColor.EvenWheelDartCarrier.strict_darts,
    ``FourColor.EulerFaithfulQuotient.nodeLabel_surjective,
    ``FourColor.EulerFaithfulQuotient.planar_and_faithful]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.P2Replay62,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData, `FourColor.check_reducible_valid,
    `FourColor.check_reducible_valid_num, `FourColor.check_reducible_valid_at]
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
    if root == ``FourColor.EulerFaithfulQuotient.planar_and_faithful then
      for needed in [``FourColor.Hypermap.eulerRhs_le_eulerLhs,
          ``FourColor.Hypermap.Plain.card_eq,
          ``FourColor.EulerFaithfulQuotient.nodeLabel_surjective] do
        unless seen.contains needed do
          throwError m!"Missing Euler or label argument: {needed}"
    if root == ``FourColor.EvenWheelDartCarrier.strict_darts then
      for needed in [``FourColor.QuotientDartGeometry.strict_darts,
          ``FourColor.EvenWheelDartCarrier.quotient_hub,
          ``FourColor.EvenWheelDartCarrier.quotient_petal] do
        unless seen.contains needed do
          throwError m!"Missing actual descent argument: {needed}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Retained wheel darts and faithful Euler law: {roots.length} roots; \
    {all.toList.length} declarations."
