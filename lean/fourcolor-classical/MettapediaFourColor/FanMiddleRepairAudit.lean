import MettapediaFourColor.FanMiddleNativeConsumers
import Lean.Util.CollectAxioms

/-!
# Audit of the uniform joint middle construction

Actual insertions, the arbitrary-length induction, complete witness
alignment and the native fan consumers are checked without original
configuration certificates or a completed Four Colour endpoint.
-/

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``MiddleFrontierWitness.cup_closed, []),
    (``MiddleFrontierWitness.four_exact, []),
    (``MiddleFrontierWitness.four_nonempty, [``KempeFourFan.prepare]),
    (``MiddleFrontierWitness.leaf_exact, []),
    (``MiddleFrontierWitness.affine_triangle, []),
    (``MiddleFrontierWitness.affine_trace, []),
    (``FanMiddleCycle.from_trace, []),
    (``FanMiddleCycle.ring_chain, []),
    (``FanMiddleInitial.compatible,
      [``MiddleFrontierWitness.leaf_closed,``MiddleFrontierWitness.rotated_closed]),
    (``FanMiddleConstruction.Frontier.advance_compatible,
      [``MiddleFrontierWitness.four_closed,``MiddleFrontierWitness.four_nonempty]),
    (``FanMiddleConstruction.Frontier.finish_compatible,
      [``FanMiddleConstruction.Frontier.advance_compatible]),
    (``FanMiddleRepair.witness,
      [``FanMiddleInitial.compatible,``FanMiddleConstruction.Frontier.finish_compatible,
        ``FanMiddleConstruction.Frontier.cap_nonempty]),
    (``FanMiddleRepair.repairs,[``FanMiddleRepair.witness,``FanMiddleRepair.domain_closed]),
    (``FanMiddleRepair.aligned,
      [``FanMiddleRepair.witness,``MiddleFrontierWitness.align_triangle,
        ``MiddleFrontierWitness.affine_trace]),
    (``FanMiddleGlue.Cover.reconstruct,[``FanMiddleRepair.aligned]),
    (``FanMiddleNative.Degree7.cover,[]),
    (``FanMiddleNative.Degree7.middle_order,[]),
    (``FanMiddleNative.Degree7.prescribed_degrees,[]),
    (``FanMiddleNative.Degree7.reconstruct,[``FanMiddleGlue.Cover.reconstruct]),
    (``FanMiddleNative.Degree8.cover,[]),
    (``FanMiddleNative.Degree8.middle_order,[]),
    (``FanMiddleNative.Degree8.prescribed_degrees,[]),
    (``FanMiddleNative.Degree8.reconstruct,[``FanMiddleGlue.Cover.reconstruct]),
    (``FanMiddleNative.Degree9.cover,[]),
    (``FanMiddleNative.Degree9.middle_order,[]),
    (``FanMiddleNative.Degree9.prescribed_degrees,[]),
    (``FanMiddleNative.Degree9.reconstruct,[``FanMiddleGlue.Cover.reconstruct]),
    (``FanMiddleNative.Degree10.cover,[]),
    (``FanMiddleNative.Degree10.middle_order,[]),
    (``FanMiddleNative.Degree10.prescribed_degrees,[]),
    (``FanMiddleNative.Degree10.reconstruct,[``FanMiddleGlue.Cover.reconstruct]),
    (``FanMiddleNative.Degree11.cover,[]),
    (``FanMiddleNative.Degree11.middle_order,[]),
    (``FanMiddleNative.Degree11.prescribed_degrees,[]),
    (``FanMiddleNative.Degree11.reconstruct,[``FanMiddleGlue.Cover.reconstruct]),
    (``FanMiddleNativeConsumers.Degree7.native_edges,[]),
    (``FanMiddleNativeConsumers.Degree7.exact_edges,
      [``FanMiddleNativeConsumers.Degree7.native_edges]),
    (``FanMiddleNativeConsumers.Degree7.source_repair,
      [``FanMiddleGlue.Cover.reconstruct,``FanCapProjection.project]),
    (``FanMiddleNativeConsumers.Degree8.native_edges,[]),
    (``FanMiddleNativeConsumers.Degree8.exact_edges,
      [``FanMiddleNativeConsumers.Degree8.native_edges]),
    (``FanMiddleNativeConsumers.Degree8.source_repair,
      [``FanMiddleGlue.Cover.reconstruct,``FanCapProjection.project])]
  let forbidden := [`sorryAx,`Lean.ofReduceBool,`FourColor.Bulk,
    `FourColor.cfred,`FourColor.reducible_all,`FourColor.fourColorTheorem,
    `FourColor.ClassicalAssembly,`FourColor.CompositionalComplete,
    `FourColor.WheelComplete,`FourColor.SkeletonComplete,`FourColor.FanComplete,
    `FourColor.FanDegreeComplete,`FourColor.WheelRepairData,`FourColor.ExceptionalRepairData]
  let allowed := [``propext,``Classical.choice,``Quot.sound]
  let mut all : NameSet := {}
  for (root,required) in contracts do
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
    for name in required do
      unless seen.contains name do
        throwError m!"Missing constructor or reconstruction dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Uniform fan middle: {contracts.length} roots; {all.toList.length} declarations; \
    standard axioms; arbitrary-length shared construction; \
    zero original certificates or complete endpoints."
