import MettapediaFourColor.NativeFiveSixOperationSupply
import Lean.Util.CollectAxioms

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor.GoertzelV24RotationTaitPotential

run_cmd do
  let env ← getEnv
  let geometric := [``FourColor.FifteenPortPentagons.inner_faces,
    ``FourColor.NativeFifteenPentagons.inner_faces,
    ``FourColor.NativeFifteenPentagons.original_face,
    ``FourColor.ExactFiveTerminalPeeling.Chain.last_peel,
    ``FourColor.NativePentacapSupply.at_last_peel,
    ``FourColor.NativePentacapSupply.from_unfilled,
    ``FourColor.NativePentacapDiamond.pattern_of_pentacap,
    ``FourColor.NativePentacapDiamond.from_unfilled]
  let consumers := [``FourColor.NativePentacapReduction.original_colourable,
    ``FourColor.NativePentacapReduction.Diamond.minimum,
    ``FourColor.NativePentacapReduction.Diamond.strict_reduction,
    ``FourColor.NativePentacapReduction.Diamond.from_unfilled,
    ``FourColor.NativeFiveSixOperationSupply.wheels,
    ``FourColor.NativeFiveSixOperationSupply.alternative]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.Present, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.P2Replay62, `FourColor.WheelComplete,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.check_reducible_valid, `FourColor.check_reducible_valid_num,
    `FourColor.check_reducible_valid_at,
    `FourColor.Hypermap.MinimalCounterExample, `FourColor.MinimalExceptionalEmbedding,
    `FourColor.ReferenceEvenWheelExclusion, `FourColor.ReferenceSixStarSupply,
    `FourColor.InducedFiveCycleFilling, `FourColor.InducedFiveCycleShore,
    `FourColor.InducedFiveCycleCrossings,
    (Name.str `Mettapedia.GraphTheory.FourColor.GoertzelV24TwoEdgeCutMinimality
      "GraphBackedVertexMinimalTaitCounterexample"),
    `Mettapedia.GraphTheory.FourColor.L0TwoFaceMinimumRepair,
    `Mettapedia.GraphTheory.FourColor.L0NativeTwoFaceRepair]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in geometric ++ consumers do
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) ||
            name.toString.startsWith "FourColor.Bulk.Cfg" then
          throwError m!"Forbidden dependency in {root}: {name}"
        if geometric.contains root &&
            ([`FourColor.Bulk, `FourColor.DiamondProfileData].any (·.isPrefixOf name)) then
          throwError m!"Finite repair dependency in geometric root {root}: {name}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.NativePentacapSupply.from_unfilled then
      for required in [``FourColor.NativeFiveShoreFilling.unfilled_large_shores,
        ``FourColor.ExactFiveTerminalPeeling.reaches_five,
        ``FourColor.ExactFiveTerminalPeeling.Chain.last_peel,
        ``FourColor.NativePentacapSupply.at_last_peel,
        ``FourColor.NativeFifteenPentagons.original_face,
        ``FourColor.FifteenPortPentagons.inner_faces] do
        unless seen.contains required do
          throwError m!"Missing source pentacap dependency: {required}"
    if root == ``FourColor.NativePentacapReduction.Diamond.from_unfilled then
      for required in [``FourColor.NativePentacapSupply.from_unfilled,
        ``FourColor.NativePentacapDiamond.pattern_of_pentacap,
        ``FourColor.PentagonalDiamondPatch.Tangle.FaceReduction.strict_reduction_of_face_pattern,
        ``FourColor.SixPortTreeReplacement.Embedded.strict_reduction,
        ``FourColor.SixPortTreeReplacement.open_reconstruct_from_tree,
        ``FourColor.DiamondProfileFamilyRepair.repair0,
        ``FourColor.DiamondProfileCertificate.repair,
        ``FourColor.NativePentacapReduction.original_colourable,
        ``colorable_four_of_dualTaitColoring] do
        unless seen.contains required do
          throwError m!"Missing actual shared diamond consumer dependency: {required}"
      unless seen.toList.any (fun name => (`FourColor.DiamondProfileData).isPrefixOf name) do
        throwError "Shared diamond finite base unexpectedly absent; revise its receipt."
    if root == ``FourColor.NativeFiveSixOperationSupply.alternative then
      for required in [``FourColor.NativePentacapReduction.Diamond.from_unfilled,
        ``FourColor.NativeFiveSixOperationSupply.wheels,
        ``FourColor.OriginalWheelSupply.strict_reduction,
        ``FourColor.JointWheelCarrierRepair.reconstruct] do
        unless seen.contains required do
          throwError m!"Missing actual source alternative dependency: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Native wheel/diamond supply: {geometric.length} geometric roots, \
    {consumers.length} consumer roots; {all.toList.length} declarations. \
    Standard axioms only. Geometry has no finite repair base; the diamond \
    consumer retains the shared profile base. No completed 4CT, original \
    configuration certificates, discharging or minimality. Output colourability \
    and at-most-seventy-two terminals remain open."
