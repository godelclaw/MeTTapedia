import MettapediaFourColor.TriangleChainContractObstruction
import Lean.Util.CollectAxioms

/-!
# Trust and semantic audit of the failed inherited contract

The negative result uses complete native maps and one whole parent field.
No original repair certificate or completed Four Colour theorem is used.
-/

open Lean Elab Command FourColor

run_cmd do
  let env ← getEnv
  let roots := [``TriangleChainContractObstruction.no_assignment_of_unselected_triangle,
    ``TriangleChainContractObstruction.assignment377,
    ``TriangleChainContractObstruction.parent_source,
    ``TriangleChainContractObstruction.no_child_assignment,
    ``TriangleChainContractObstruction.no_child_trace,
    ``TriangleChainContractObstruction.no_native_child_source,
    ``TriangleChainContractObstruction.insertion360_377,
    ``TriangleChainContractObstruction.triangle360_377,
    ``TriangleChainContractObstruction.marks360_377,
    ``TriangleChainContractObstruction.lower360_377,
    ``TriangleChainContractObstruction.upper360_377,
    ``TriangleChainResidualInputs.invalid360,
    ``TriangleChainResidualInputs.valid377]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.reducible_all,
    `FourColor.ClassicalAssembly.no_minimalCounterExample,
    `FourColor.CompositionalComplete, `FourColor.FanDegreeComplete,
    `FourColor.BoundaryTriangleExtensionComplete, `FourColor.TriangleChainComplete,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let name := todo.head!
    todo := todo.tail!
    if !seen.contains name then
      seen := seen.insert name
      if forbidden.any (·.isPrefixOf name) then
        throwError m!"Forbidden dependency: {name}"
      if let some info := env.find? name then
        todo := info.getUsedConstantsAsSet.toList ++ todo
  for root in roots do
    for name in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains name do
        throwError m!"Unexpected axiom in {root}: {name}"
  logInfo m!"Inherited contract obstruction: {roots.length} roots; \
    {seen.toList.length} declarations; no original repair certificates; standard axioms."
