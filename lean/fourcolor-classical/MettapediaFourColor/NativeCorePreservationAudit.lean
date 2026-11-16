import MettapediaFourColor.CoreWheelRemote
import MettapediaFourColor.NativeCoreFourFold
import MettapediaFourColor.NativeCoreTwoStar
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.CoreRemoteQuotient.neighbourEquiv,
    ``FourColor.CoreRemoteQuotient.degree,
    ``FourColor.CoreRemoteQuotient.remote_fives,
    ``FourColor.CoreWheelRemote.original_sphere,
    ``FourColor.CoreFourFoldRemote.primal_map,
    ``FourColor.CoreFourFoldRemote.remote_minimum,
    ``FourColor.CoreFourFoldRemote.remote_fives,
    ``FourColor.NativeCoreCurvature.neighbours_le_degree,
    ``FourColor.NativeCoreCurvature.budget,
    ``FourColor.NativeCoreCurvature.supplied_low,
    ``FourColor.NativeCoreFourFold.remote_degree,
    ``FourColor.NativeCoreFourFold.remote_fives,
    ``FourColor.NativeCoreFourFold.preserves_and_supplies,
    ``FourColor.NativeCoreTwoStar.remote_degree,
    ``FourColor.NativeCoreTwoStar.remote_fives,
    ``FourColor.NativeCoreTwoStar.reconstruct,
    ``FourColor.NativeCoreTwoStar.preserves_and_supplies]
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
    if root == ``FourColor.NativeCoreFourFold.preserves_and_supplies then
      for required in [``FourColor.EulerianSphere.curvature,
        ``FourColor.NativeCoreCurvature.budget,
        ``FourColor.NativeCoreFourFold.remote_degree,
        ``FourColor.NativeCoreFourFold.remote_fives,
        ``FourColor.EulerianFourStar.sphere_reduced,
        ``FourColor.EulerianFourStar.reduced_dart_count,
        ``FourColor.FourFoldFourColouring.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing degree preservation or complete fold reconstruction: {required}"
    if root == ``FourColor.NativeCoreTwoStar.preserves_and_supplies then
      for required in [``FourColor.EulerianSphere.curvature,
        ``FourColor.NativeCoreCurvature.budget,
        ``FourColor.NativeCoreTwoStar.remote_degree,
        ``FourColor.NativeCoreTwoStar.remote_fives,
        ``FourColor.EulerianTwoStar.sphere_reduced,
        ``FourColor.EulerianTwoStar.dart_count_reduced,
        ``FourColor.NativeCoreTwoStar.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing degree preservation or complete deletion reconstruction: {required}"
    if root == ``FourColor.CoreWheelRemote.original_sphere then
      for required in [``FourColor.CoreWheelRemote.single_core,
        ``FourColor.CoreRemoteQuotient.neighbourEquiv,
        ``FourColor.SphericalSixStarSupply.curvature] do
        unless seen.contains required do
          throwError m!"Missing actual wheel quotient or source Euler input: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native core preservation: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. Wheel remote degrees and native fold/deletion curvature \
    are preserved, with complete colouring witnesses and actual dart descent. \
    Universal entry, move selection, native normalization and terminals remain open."
