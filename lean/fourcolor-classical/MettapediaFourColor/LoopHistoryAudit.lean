import MettapediaFourColor.OctahedralLoopHistory
import MettapediaFourColor.BranchingClosureAudit
import Lean.Util.CollectAxioms

/-! # Independence of the current-component switch history -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.OctahedralLoopHistory.component_vertices,
    ``FourColor.OctahedralLoopHistory.lowerField,
    ``FourColor.OctahedralLoopHistory.second_component_current,
    ``FourColor.OctahedralLoopHistory.finalField,
    ``FourColor.OctahedralLoopHistory.final_is_reconstruction_field]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.fourColorTheorem,
    `FourColor.ClassicalAssembly, `FourColor.CompositionalComplete, `FourColor.WheelComplete,
    `FourColor.Configurations, `FourColor.check_reducible_valid, `FourColor.reducible_all,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.DiamondProfileData, `FourColor.P2Replay62,
    `FourColor.ReferenceEvenWheelExclusion, `FourColor.ReferenceJointWheelExclusion,
    `FourColor.Hypermap.MinimalCounterExample, `FourColor.TwoChordCap.capField]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
    let mut todo := [root]
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !all.contains name then
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden dependency in loop history: {name}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Loop history: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only; actual current component and complete proper fields."
