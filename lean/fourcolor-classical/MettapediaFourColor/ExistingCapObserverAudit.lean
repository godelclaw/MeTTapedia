import MettapediaFourColor.ExistingCapObserverObstruction
import Lean.Util.CollectAxioms

/-! # Audit of the actual existing-cap observation counterexample -/

open Lean Elab Command FourColor ExistingCapObserverObstruction

run_cmd do
  let env ← getEnv
  let contracts : List (Name × List Name) := [
    (``cyclic,[]), (``triangular,[]), (``connected,[]), (``darts,[]),
    (``planar,[``cyclic,``triangular,``connected,``darts]),
    (``triangle_face,[]), (``quadrilateral_not_face,[]),
    (``triangle_observation,[]), (``face_observation_closed,[``triangle_observation]),
    (``first_not_observed,[]), (``second_not_observed,[]), (``whole,[]),
    (``initial,[``whole]),
    (``refined_observation_not_closed,[``initial,``first_not_observed,``second_not_observed]),
    (``counterexample,[``face_observation_closed,``refined_observation_not_closed]),
    (``native_counterexample,[``planar,``counterexample])]
  let forbidden := [`sorryAx,`Lean.ofReduceBool,`FourColor.Bulk,
    `FourColor.cfred,`FourColor.reducible_all,`FourColor.fourColorTheorem,
    `FourColor.ClassicalAssembly,`FourColor.CompositionalComplete,
    `FourColor.WheelComplete,`FourColor.SkeletonComplete,`FourColor.FanComplete,
    `FourColor.FanDegreeComplete,`FourColor.WheelRepairData,`FourColor.ExceptionalRepairData]
  let allowed := [``propext,``Classical.choice,``Quot.sound]
  let mut all : NameSet := {}
  for (root,required) in contracts do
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
    for name in required do
      unless seen.contains name do
        throwError m!"Missing native observation dependency in {root}: {name}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Existing cap observer: {contracts.length} roots; {all.toList.length} declarations; \
    actual planar tetrahedron; standard axioms; \
    zero original certificates or complete endpoints."
