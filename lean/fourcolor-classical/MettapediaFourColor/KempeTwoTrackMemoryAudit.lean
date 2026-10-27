import MettapediaFourColor.KempeTwoTrackMemory
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor.KempeTwoTrackMemory

run_cmd do
  let env ← getEnv
  let roots := [``double_injective, ``payload_injective, ``match_exact,
    ``proper_domain, ``balanced_diagram, ``columns_ring, ``palette_prefix_injective,
    ``prefix_states_injective, ``state_lower_bound]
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
    if root == ``state_lower_bound then
      for needed in [``FourColor.matchg, ``match_exact, ``columns_ring,
          ``prefix_states_injective] do
        unless seen.contains needed do
          throwError m!"Missing exact parser or prefix dependency: {needed}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Two-track matching memory: {roots.length} roots."
  logInfo m!"Dependency closure: {all.toList.length} declarations."
