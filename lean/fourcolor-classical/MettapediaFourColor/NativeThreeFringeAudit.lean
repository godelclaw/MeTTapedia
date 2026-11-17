import MettapediaFourColor.NativeThreeFringeSupply
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.NativeThreeFringeSupply.packing,
    ``FourColor.NativeThreeFringeSupply.curvature_balance,
    ``FourColor.NativeThreeFringeSupply.isolated_budget_lower,
    ``FourColor.NativeThreeFringeSupply.supplied,
    ``FourColor.NativeThreeFringeSupply.ordered]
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
    if root == ``FourColor.NativeThreeFringeSupply.packing then
      unless seen.contains ``FourColor.EulerianFourStar.consecutive_neighbour_edge do
        throwError "Fringe packing must retain the actual triangular face"
    if root == ``FourColor.NativeThreeFringeSupply.curvature_balance then
      unless seen.contains ``FourColor.EulerianSphere.curvature do
        throwError "Fringe balance must use native spherical Euler curvature"
    if root == ``FourColor.NativeThreeFringeSupply.ordered then
      for required in [``FourColor.NativeThreeFringeSupply.supplied,
        ``FourColor.NativeThreeFringeSupply.packing,
        ``FourColor.NativeThreeFringeSupply.curvature_balance] do
        unless seen.contains required do
          throwError m!"Missing geometric fringe supplier: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native three-fringe supply: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. At most five TOTAL odd vertices outside the core \
    supply a four-valent fringe or a three-valent fringe with an actual odd \
    noncore neighbour. Parallel edge occurrences are retained. This total-odd \
    hypothesis is not supplied by the original twelve-remote-five entry. \
    Native three-deletion, larger-budget selection and all terminals remain open."
