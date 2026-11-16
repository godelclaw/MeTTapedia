import MettapediaFourColor.CoreFringeFoldSupply
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.CoreFringeCurvature.remote_budget,
    ``FourColor.CoreFringeCurvature.supplied_low,
    ``FourColor.CoreFringeCurvature.sharp_six,
    ``FourColor.CoreFringeCurvature.spherical_supplier,
    ``FourColor.CoreFringeFoldSupply.supplied]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.Present, `FourColor.Configurations,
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
    `Mettapedia.GraphTheory.FourColor.L0NativeTwoFaceRepair,
    (Name.str `Mettapedia.GraphTheory.FourColor.GoertzelV24TwoEdgeCutMinimality
      "GraphBackedVertexMinimalTaitCounterexample")]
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
    if root == ``FourColor.CoreFringeFoldSupply.supplied then
      for required in [``FourColor.SphericalSixStarSupply.curvature,
        ``FourColor.CoreFringeCurvature.remote_budget,
        ``FourColor.EulerianFourStarSupply.supplied_fold,
        ``FourColor.EulerianFourStar.reduced_dart_count,
        ``FourColor.FourFoldFourColouring.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing geometric supply or complete reconstruction: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Core fringe: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. Curvature supplies an actual strict four-fold with \
    complete colouring reconstruction. Entry, domain preservation and terminals remain open."
