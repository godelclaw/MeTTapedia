import MettapediaFourColor.StripCapReleasedGeometry
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor.StripCapReleasedEdge FourColor.StripCapReleasedGeometry

run_cmd do
  let env ← getEnv
  let roots := [``planar, ``common_exterior, ``diagonal_flip, ``forced_defect,
    ``no_common_field, ``release_exact, ``history, ``history_length,
    ``preserves_final_field, ``old_diagonal_released, ``parent_profile,
    ``auxiliary_iso, ``target_iso, ``ordered_boundary, ``local_cap_hypotheses]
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
    let required := if root == ``history then
        [``certificate, ``switch_eq, ``SimpleGraph.KempeSeparatedChains.Certificate.step,
          ``Mettapedia.GraphTheory.FourColor.KempeChainCertificate.Step.switch]
      else if root == ``no_common_field then [``forced_defect]
      else []
    for needed in required do
      unless seen.contains needed do
        throwError m!"Missing physical or obstruction dependency in {root}: {needed}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Released strip cap: {roots.length} roots."
  logInfo m!"Dependency closure: {all.toList.length} declarations."
