import MettapediaFourColor.MixedDiamondControlReconstruction
import Lean.Util.CollectAxioms

/-! Audit of complete reconstruction and actual geometry of the mixed control. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.ThreeImageReconstruction.reconstruct,
    ``FourColor.ThreeImageReconstruction.single,
    ``FourColor.MixedDiamondControlSource.sphere,
    ``FourColor.MixedDiamondControlExterior.planar,
    ``FourColor.MixedDiamondControlTerminal.colourable,
    ``FourColor.MixedDiamondControlChain.step,
    ``FourColor.MixedDiamondControlChain.strict,
    ``FourColor.MixedDiamondControlChain.contracted_le,
    ``FourColor.MixedDiamondControlDarts.graph_exact,
    ``FourColor.MixedDiamondControlDarts.injective,
    ``FourColor.MixedDiamondControlDarts.reversal,
    ``FourColor.MixedDiamondControlReconstruction.sourceIso,
    ``FourColor.MixedDiamondControlReconstruction.exterior_rotation,
    ``FourColor.MixedDiamondControlReconstruction.operation,
    ``FourColor.MixedDiamondControlReconstruction.colourable,
    ``FourColor.MixedDiamondControlReconstruction.dart_drop]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Bulk, `FourColor.Present, `FourColor.Reduce,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all,
    `FourColor.DiamondJointRepair.valid_contract, `FourColor.DiamondJointRepair.reducible,
    `FourColor.NativeSourceReturnFrontier.SourceSmaller,
    `FourColor.NativeTwoSeamContinuation.Smaller]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
    let some info := env.find? root | throwError m!"Missing theorem: {root}"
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
    if root == ``FourColor.MixedDiamondControlReconstruction.colourable then
      for required in [``FourColor.NativeSevenOdd.colourable,
          ``FourColor.MixedDiamondControlChain.reconstruct,
          ``FourColor.AmbientDiamondContractRepair.colourable,
          ``FourColor.DiamondJointRepair.contract_repair,
          ``FourColor.GraphTraceAlignment.align,
          ``FourColor.ThreeImageReconstruction.reconstruct,
          ``FourColor.MixedDiamondControlReconstruction.source_edges_exact] do
        unless seen.contains required do
          throwError m!"Missing closed shared-field reconstruction: {required}"
      unless info.type.getUsedConstantsAsSet.toList.all
          (fun name => !(`FourColor.NativeSixOdd.Smaller).isPrefixOf name) do
        throwError "A recursive colouring input remains in the closed theorem"
    if root == ``FourColor.MixedDiamondControlReconstruction.operation then
      for required in [``FourColor.MixedDiamondControlSource.sphere,
          ``FourColor.MixedDiamondControlTerminal.sphere,
          ``FourColor.MixedDiamondControlDarts.graph_exact,
          ``FourColor.MixedDiamondControlDarts.injective,
          ``FourColor.MixedDiamondControlDarts.reversal,
          ``FourColor.MixedDiamondControlReconstruction.strict_darts] do
        unless seen.contains required do
          throwError m!"Missing actual endpoint geometry: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Mixed diamond control: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. The literal source and terminal spheres, exact \
    exterior interpretation, ordered disk, complete shared reconstruction \
    and reversal-preserving dart injection are proved. The closed source \
    theorem has no recursive colouring input. No original configuration \
    certificate or completed 4CT is used. Original five/six reachability \
    and universal geometric supply remain unproved."

#check FourColor.MixedDiamondControlReconstruction.colourable
#check FourColor.MixedDiamondControlReconstruction.operation
