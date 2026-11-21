import MettapediaFourColor.AmbientDiamondContractRepair
import Lean.Util.CollectAxioms

/-! Audit of the actual exterior interpretation of shared diamond repair. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.AmbientDiamondContractRepair.label_port,
    ``FourColor.AmbientDiamondContractRepair.separated_of_no_chords,
    ``FourColor.AmbientDiamondContractRepair.centre_ne,
    ``FourColor.AmbientDiamondContractRepair.reconstruct,
    ``FourColor.AmbientDiamondContractRepair.colourable]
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
    let some _ := env.find? root | throwError m!"Missing theorem: {root}"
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
    if root == ``FourColor.AmbientDiamondContractRepair.colourable then
      for required in [``FourColor.AmbientDiamondContractRepair.separated_of_no_chords,
          ``FourColor.AmbientDiamondContractRepair.centre_ne,
          ``FourColor.DiamondBoundaryRepair.repair,
          ``FourColor.DiamondJointRepair.contract_repair,
          ``FourColor.DiamondJointRepair.terminal_realized,
          ``FourColor.PlanarGraphBoundaryClosure.rotation_closed,
          ``FourColor.GraphTraceAlignment.align,
          ``Mettapedia.GraphTheory.FourColor.DiamondBoundaryElimination.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing actual exterior or joint witness obligation: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Ambient diamond contract: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. Existing joint repair and its actual local witnesses \
    are reused; original configuration certificates and 4CT are excluded. \
    The actual disk supplies Kempe closure and one complete exterior field \
    aligns with both reconstructed insertions. Occurrence supply, the \
    contracted map's degree admission and universal five/six closure remain open."

#check FourColor.AmbientDiamondContractRepair.colourable
