import MettapediaFourColor.TriangleChainMinPlus
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor.TriangleChainMinPlus

run_cmd do
  let env ← getEnv
  let roots := [``matrix_le_cost, ``matrix_attained, ``matrix_cons,
    ``dynamic_eq_matrix, ``dynamic_reconstruct_caps, ``pairAt_index,
    ``read_pack, ``read_cached, ``cached_reconstruct_caps]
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
    if root == ``cached_reconstruct_caps then
      for needed in [``matrix_cons, ``read_pack, ``pairAt_index,
          ``FourColor.TriangleChainTransfer.transfer_iff,
          ``FourColor.TriangleChainTransfer.reconstruct_caps] do
        unless seen.contains needed do
          throwError m!"Missing finite-table reconstruction in {root}: {needed}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Cached triangle-chain transfer: {roots.length} roots."
  logInfo m!"Dependency closure: {all.toList.length} declarations."
