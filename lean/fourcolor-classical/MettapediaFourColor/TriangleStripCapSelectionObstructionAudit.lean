import MettapediaFourColor.TriangleStripCapSelectionObstruction
import Lean.Util.CollectAxioms

open Lean Elab Command FourColor.TriangleStripCapSelectionObstruction

run_cmd do
  let env ← getEnv
  let roots := [``joint_cap_first_edges, ``chord_excludes_joint_cap, ``planar,
    ``exterior_closed, ``parentColour, ``initially_compatible, ``parent_excluded,
    ``two_cap_repair_impossible, ``target_excluded]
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
    if root == ``two_cap_repair_impossible then
      for needed in [``exterior_closed, ``parent_excluded, ``exteriorColour] do
        unless seen.contains needed do
          throwError m!"Missing actual exterior in {root}: {needed}"
    if root == ``exterior_closed then
      for needed in [``planar, ``FourColor.PlanarGraphBoundaryClosure.rotation_closed] do
        unless seen.contains needed do
          throwError m!"Missing disk geometry in {root}: {needed}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Strip cap selection obstruction: {roots.length} roots; {all.toList.length} declarations."
