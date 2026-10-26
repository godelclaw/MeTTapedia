import MettapediaFourColor.TriangleChainTransfer
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor.TriangleChainTransfer

run_cmd do
  let env ← getEnv
  let roots := [``pair_count, ``origin_edge, ``frontier_edge, ``cost_le_two,
    ``cost_zero, ``transfer_iff, ``transfer_zero_iff, ``matrix_zero,
    ``matrix_one, ``matrix_zero_witness, ``matrix_one_witness,
    ``reconstruct_caps, ``matrix_reconstruct_caps]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.reducible_all,
    `FourColor.reducibility, `FourColor.DiamondProfileData,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData]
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
    if root == ``matrix_reconstruct_caps then
      for needed in [``transfer_iff, ``cost_zero, ``matrix_zero,
          ``FourColor.BoundaryEarRepair.extend] do
        unless seen.contains needed do
          throwError m!"Missing complete colouring reconstruction in {root}: {needed}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Joint triangle-chain transfer: {roots.length} roots; {all.toList.length} declarations."
