import MettapediaFourColor.CoreWheelAdjacentDigons
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.AdjacentDigonSuppression.adjacent_faces,
    ``FourColor.AdjacentDigonSuppression.next_returns,
    ``FourColor.AdjacentDigonSuppression.next_distinct,
    ``FourColor.AdjacentDigonSuppression.missing_pair,
    ``FourColor.AdjacentDigonSuppression.dart_count,
    ``FourColor.CoreWheelAdjacentDigons.after_corner,
    ``FourColor.CoreWheelAdjacentDigons.next_hat,
    ``FourColor.CoreWheelAdjacentDigons.opposite_returns,
    ``FourColor.CoreWheelAdjacentDigons.supplied]
  let forbidden := [`FourColor.NativeCoreCurvature.supplied_low,
    `FourColor.CoreFringeCurvature.supplied_low,
    `FourColor.CoreFringeCurvature.spherical_supplier,
    `sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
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
    if root == ``FourColor.CoreWheelAdjacentDigons.supplied then
      for required in [``FourColor.CoreWheelNativeDigon.face_guards,
        ``FourColor.CoreWheelAdjacentDigons.opposite_returns,
        ``FourColor.CoreWheelAdjacentDigons.after_corner,
        ``FourColor.CoreWheelAdjacentDigons.next_hat,
        ``FourColor.AdjacentDigonSuppression.next_returns,
        ``FourColor.AdjacentDigonSuppression.next_distinct] do
        unless seen.contains required do
          throwError m!"Missing actual facial supply or surviving second digon: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Adjacent wheel digons: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. Actual consecutive wheel triangles supply both opposite \
    digons, and the second survives the first paired suppression. Any double \
    deletion loses four actual darts and excludes two distinct original \
    incidences. The second terminal guard, normalization with these exclusions \
    and the final native low-degree consumer remain separate."
