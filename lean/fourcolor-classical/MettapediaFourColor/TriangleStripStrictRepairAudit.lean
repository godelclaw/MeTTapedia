import MettapediaFourColor.TriangleStripStrictRepair
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor.TriangleStripStrictRepair

run_cmd do
  let env ← getEnv
  let roots := [``source_planar, ``target_planar, ``strict_descent, ``deletion_exact,
    ``retained_adjacency, ``hole_exact, ``target_degrees, ``source_core, ``target_core,
    ``chains_connected, ``chains_exact, ``no_whole_history_finishes,
    ``partial_deletion_exact, ``initially_restricts, ``switch_eq,
    ``partial_repair_exists, ``partial_history_length]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.DiamondProfileData,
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
    if root == ``no_whole_history_finishes then
      for needed in [``chains_connected, ``chains_exact,
          ``Mettapedia.GraphTheory.FourColor.KempePaletteRigidity.history_paletteOrbit] do
        unless seen.contains needed do
          throwError m!"Missing physical history invariant in {root}: {needed}"
    if root == ``partial_repair_exists then
      for needed in [``partialHistory, ``switch_eq, ``certificate, ``reconstructs] do
        unless seen.contains needed do
          throwError m!"Missing physical reconstruction in {root}: {needed}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Strict strip repair: {roots.length} roots; {all.toList.length} declarations."
