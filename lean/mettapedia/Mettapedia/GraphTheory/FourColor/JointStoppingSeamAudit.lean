import Mettapedia.GraphTheory.FourColor.StoppedJointSeam
import Lean.Util.CollectAxioms

/-! Audit the literal two-row stop, exact original-cap guards and two
successive reconstructions. The fixed chorded terminal uses an existing
source witness; generic reductions and the residual consumer do not.
-/

open Lean Elab Command
open Mettapedia.GraphTheory.FourColor

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let roots : List (Name × List Name) := [
    (``JointStoppingSeamReduction.return_eq, []),
    (``JointStoppingSeamReduction.shores, []),
    (``JointStoppingSeamReduction.retainedStars, []),
    (``JointStoppingSeamReduction.reducing_stop,
      [``JointStoppingSeamReduction.shores,
       ``JointStoppingSeamReduction.retainedStars,
       ``ZigzagRing.ShiftedWiring.Geometry.strict_reduction,
       ``ZigzagRing.ShiftedWiring.Geometry.reconstruct_colour]),
    (``JointStoppingSeamReduction.terminal_colour, []),
    (``OriginalCapShortReturns.reading_rotation, []),
    (``OriginalCapShortReturns.port_return,
      [``OriginalCapShortReturns.reading_injective,
       ``OriginalCapShortReturns.phi_boundary,
       ``OriginalCapShortReturns.phi_interior]),
    (``OriginalCapShortReturns.open_colour, []),
    (``StoppedJointSeam.residual_raw_returns, []),
    (``StoppedJointSeam.residual_ports,
      [``StoppedJointSeam.residual_raw_returns, ``OriginalCapShortReturns.port_return]),
    (``StoppedJointSeam.chorded_raw_returns, []),
    (``StoppedJointSeam.chorded_ports,
      [``StoppedJointSeam.chorded_raw_returns, ``OriginalCapShortReturns.port_return]),
    (``StoppedJointSeam.Residual.reducing_stop,
      [``JointStoppingSeamReduction.reducing_stop, ``StoppedJointSeam.residual_ports]),
    (``StoppedJointSeam.Residual.two_deletions,
      [``SerialTwoRowDeletion.RetainedStars.comp]),
    (``StoppedJointSeam.Residual.two_reconstructions,
      [``StoppedJointSeam.Residual.reducing_stop, ``StoppedResidualCorridor.local_reduction]),
    (``StoppedJointSeam.Chorded.reducing_stop,
      [``JointStoppingSeamReduction.reducing_stop, ``StoppedJointSeam.chorded_ports]),
    (``StoppedJointSeam.Chorded.terminal_colorable,
      [``JointStoppingSeamReduction.terminal_colour,
       ``OriginalCapShortReturns.open_colour, ``StoppedJointSeam.chorded_native_joint,
       ``StoppedRowCommandConsumers.ChordedC32.reconstructed_tait]),
    (``StoppedJointSeam.Chorded.two_deletions,
      [``SerialTwoRowDeletion.RetainedStars.comp]),
    (``StoppedJointSeam.Chorded.two_reconstructions,
      [``StoppedJointSeam.Chorded.reducing_stop, ``StoppedSixPortCorridor.local_reduction]),
    (``StoppedJointSeam.Chorded.aligned_odd_height_colorable,
      [``StoppedJointSeam.Chorded.terminal_colorable,
       ``ZigzagRing.phaseClosed_reconstruct_many]),
    (``StoppedJointSeam.Chorded.recognized_odd_branch,
      [``StoppedJointSeam.Chorded.aligned_odd_height_colorable,
       ``StoppedSixPortCorridor.occurrence, ``StoppedSixPortCorridor.occurrence_rotation]),
    (``StoppedJointSeam.Chorded.odd_branch_vertices, [])]
  let nativeConsumers : List Name := [
    ``StoppedJointSeam.Chorded.terminal_colorable,
    ``StoppedJointSeam.Chorded.aligned_odd_height_colorable,
    ``StoppedJointSeam.Chorded.recognized_odd_branch]
  let genericRoots : List Name := [
    ``JointStoppingSeamReduction.return_eq, ``JointStoppingSeamReduction.shores,
    ``JointStoppingSeamReduction.retainedStars, ``JointStoppingSeamReduction.reducing_stop,
    ``JointStoppingSeamReduction.terminal_colour,
    ``OriginalCapShortReturns.reading_rotation, ``OriginalCapShortReturns.port_return,
    ``OriginalCapShortReturns.open_colour]
  let forbidden : List Name := [
    `sorryAx, `Lean.ofReduceBool, `FourColor, `MettapediaFourColor,
    `Mettapedia.GraphTheory.Basic,
    `Mettapedia.GraphTheory.FourColor.GoertzelV24FiveTubeExclusion,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.ChordedC32.repair_result,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.ChordedC32.stage1,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.ChordedC32.stage2,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.ChordedC32.stage3,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.repair_result,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.reconstructed,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.reconstructed_tait,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.reconstructedWord,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.stage1,
    `Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers.Residual228.stage2]
  let mut inspected : NameSet := {}
  for (root, required) in roots do
    let mut seen : NameSet := {}
    let mut todo := [root]
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        inspected := inspected.insert name
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    for name in required do
      unless seen.contains name do
        throwError m!"Required dependency {name} is absent from {root}"
    for name in seen.toList do
      if forbidden.any (·.isPrefixOf name) then
        throwError m!"Forbidden dependency in {root}: {name}"
      if !nativeConsumers.contains root &&
          (name == ``StoppedRowCommandConsumers.ChordedC32.reconstructed_tait ||
           name == ``StoppedRowCommandConsumers.ChordedC32.reconstructedWord) then
        throwError m!"Generic theorem {root} uses the fixed terminal colouring"
      if genericRoots.contains root &&
          (`Mettapedia.GraphTheory.FourColor.StoppedRowCommandConsumers).isPrefixOf name then
        throwError m!"Uniform theorem {root} uses a source fixture: {name}"
    let axioms ← liftCoreM <| collectAxioms root
    for name in axioms do
      unless allowed.contains name do
        throwError m!"Unexpected axiom in {root}: {name}"
    logInfo m!"Audited {root}: {axioms.toList}"
  logInfo m!"Joint stopping seam: {roots.length} roots; \
    {inspected.toList.length} declarations in the combined dependency closure; \
    complete Four Colour and supplied repair histories absent; \
    the existing chorded witness is confined to native terminal consumers."
