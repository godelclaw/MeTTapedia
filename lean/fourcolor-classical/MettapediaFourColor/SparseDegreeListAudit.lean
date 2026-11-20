import MettapediaFourColor.SparseDegreeListNativeControl
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.SparseDegreeListObstruction.Post.sphere,
    ``FourColor.SparseDegreeListObstruction.Post.degree_profile,
    ``FourColor.SparseDegreeListObstruction.Parent.sphere,
    ``FourColor.SparseDegreeListObstruction.Parent.frame,
    ``FourColor.SparseDegreeListObstruction.Parent.isolated,
    ``FourColor.SparseDegreeListObstruction.Parent.retained_edges,
    ``FourColor.SparseDegreeListNativeControl.iso,
    ``FourColor.SparseDegreeListNativeControl.geometry,
    ``FourColor.SparseDegreeListNativeControl.dart_count,
    ``FourColor.SparseDegreeListNativeControl.strict_darts,
    ``FourColor.SparseDegreeListNativeControl.reconstruct]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.NativeCoreCurvature.supplied_low,
    `FourColor.CoreFringeCurvature.supplied_low,
    `FourColor.CoreFringeCurvature.spherical_supplier,
    `FourColor.Bulk, `FourColor.Present, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.P2Replay62, `FourColor.WheelComplete,
    `FourColor.DiamondProfileData, `FourColor.WheelRepairData,
    `FourColor.ExceptionalRepairData, `FourColor.NativePentacapReduction,
    `FourColor.check_reducible_valid, `FourColor.check_reducible_valid_num,
    `FourColor.check_reducible_valid_at,
    `FourColor.Hypermap.MinimalCounterExample, `FourColor.MinimalExceptionalEmbedding,
    `FourColor.ReferenceEvenWheelExclusion, `FourColor.ReferenceSixStarSupply,
    `Mettapedia.GraphTheory.FourColor.L0TwoFaceMinimumRepair,
    `Mettapedia.GraphTheory.FourColor.L0NativeTwoFaceRepair]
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
    if root == ``FourColor.SparseDegreeListNativeControl.iso then
      for required in [``FourColor.NativeThreeStar.induced_adjacency,
        ``FourColor.SparseDegreeListObstruction.Parent.retained_edges] do
        unless seen.contains required do
          throwError m!"Missing actual native deletion graph bridge: {required}"
    if root == ``FourColor.SparseDegreeListNativeControl.reconstruct then
      unless seen.contains ``FourColor.NativeThreeStar.reconstruct do
        throwError "Missing complete native ear reconstruction"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Sparse degree-list geometric control: {roots.length} roots; \
    {all.toList.length} declarations. Standard axioms only. The actual \
    spherical parent has the saturated one-ear native frame; its actual \
    deletion child is isomorphic to the independent-set test graph. \
    The selection obstruction is program-checked separately. No Lean \
    colouring obstruction or original-source reachability is claimed."
