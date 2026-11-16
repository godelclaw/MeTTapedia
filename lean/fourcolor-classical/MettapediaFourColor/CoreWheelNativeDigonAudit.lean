import MettapediaFourColor.CoreWheelNativeDigon
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.PairedDartDeletion.node_iff,
    ``FourColor.PairedDartDeletion.planar,
    ``FourColor.PairedDartDeletion.dart_count,
    ``FourColor.PairedDartDeletion.digon_replacement,
    ``FourColor.PairedDartDeletion.realizes,
    ``FourColor.PairedDartDeletion.reconstruct_colouring,
    ``FourColor.QuotientDigonDeletion.corner_supplier,
    ``FourColor.QuotientDigonDeletion.suppress,
    ``FourColor.QuotientDigonDeletion.reconstruct,
    ``FourColor.CoreWheelNativeDigon.face_guards,
    ``FourColor.CoreWheelNativeDigon.supplied,
    ``FourColor.CoreWheelNativeDigon.reconstruct]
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
    if root == ``FourColor.CoreWheelNativeDigon.supplied then
      for required in [``FourColor.CoreWheelNativeDigon.face_guards,
        ``FourColor.QuotientDigonDeletion.corner_supplier,
        ``FourColor.QuotientDigonDeletion.suppress,
        ``FourColor.PairedDartDeletion.planar,
        ``FourColor.PairedDartDeletion.dart_count,
        ``FourColor.PairedDartDeletion.realizes,
        ``FourColor.JointWheelCarrierPlanar.planar_and_faithful] do
        unless seen.contains required do
          throwError m!"Missing native digon, strict geometry or edge interpretation: {required}"
    if root == ``FourColor.CoreWheelNativeDigon.reconstruct then
      for required in [``FourColor.QuotientDigonDeletion.reconstruct,
        ``FourColor.PairedDartDeletion.reconstruct_colouring,
        ``FourColor.PairedDartDeletion.label_surjective,
        ``FourColor.PairedDartDeletion.node_iff,
        ``FourColor.JointWheelReconstruction.reconstruct,
        ``FourColor.JointWheelReconstruction.reconstruct_unchanged] do
        unless seen.contains required do
          throwError m!"Missing complete shared colouring witness: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native wheel digon: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. An actual wheel triangle supplies a planar paired-edge \
    deletion with exactly two fewer darts, unchanged quotient adjacency and \
    complete smaller-carrier colouring reconstruction. Iterated normalization, \
    triangular native output and universal colouring remain open."
