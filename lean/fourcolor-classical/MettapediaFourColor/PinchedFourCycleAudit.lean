import MettapediaFourColor.TwoTipPinchedRecognition
import MettapediaFourColor.FourCycleShoreReconstruction
import Lean.Util.CollectAxioms

/-! Dependency audit of the physical supplier obstruction and four-cycle witnesses. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.TwoTipPinchedControl.sphere,
    ``FourColor.TwoTipPinchedControl.outside_profile,
    ``FourColor.TwoTipPinchedControl.rim_chordless,
    ``FourColor.TwoTipPinchedControl.repeated_extra,
    ``FourColor.TwoTipPinchedControl.four_cycle,
    ``FourColor.TwoTipPinchedControl.complement_disconnected,
    ``FourColor.TwoTipPinchedControl.shore_partition,
    ``FourColor.TwoTipPinchedControl.shore_boundary_degrees,
    ``FourColor.TwoTipPinchedRecognition.form,
    ``FourColor.TwoTipPinchedRecognition.not_model_independent,
    ``FourColor.FourCycleKempeStates.adjacent_partner,
    ``FourColor.FourCycleKempeStates.escape_distinct,
    ``FourColor.FourCycleKempeStates.common_state,
    ``FourColor.FourCycleJointColouring.alternatives02,
    ``FourColor.FourCycleJointColouring.alternatives13,
    ``FourColor.FourCycleJointColouring.compatible,
    ``FourColor.FourCycleShoreReconstruction.reconstruct]
  let forbidden := [`sorryAx, `Lean.ofReduceBool,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.TriangleChainComplete,
    `FourColor.Present, `FourColor.Reduce, `FourColor.Configurations,
    `FourColor.theConfig, `FourColor.theRedpart, `FourColor.Discharge,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.P2Replay62, `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.GraphBackedVertexMinimalTaitCounterexample,
    `FourColor.checkCert_sound, `FourColor.check_reducible_valid,
    `FourColor.reducibility, `FourColor.reducible_all,
    `FourColor.NativeTwoSeamContinuation.Smaller,
    `FourColor.NativeSourceReturnFrontier.SourceSmaller]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in roots do
    unless env.contains root do throwError m!"Missing pinched four-cycle root: {root}"
    let mut todo := [root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if !seen.contains name then
        seen := seen.insert name
        all := all.insert name
        if forbidden.any (·.isPrefixOf name) then
          throwError m!"Forbidden pinched four-cycle dependency in {root}: {name}"
        if let some declaration := env.find? name then
          todo := declaration.getUsedConstantsAsSet.toList ++ todo
    if root == ``FourColor.TwoTipPinchedRecognition.not_model_independent then
      for required in [``FourColor.TwoTipPinchedRecognition.form,
          ``FourColor.TwoTipPinchedRecognition.first_hats,
          ``FourColor.TwoTipPinchedControl.attachment_edge] do
        unless seen.contains required do
          throwError m!"Missing actual attachment interpretation: {required}"
    if root == ``FourColor.FourCycleShoreReconstruction.reconstruct then
      for required in [``FourColor.FourCycleJointColouring.compatible,
          ``FourColor.FourCycleKempeStates.common_state,
          ``FourColor.FourCycleKempeStates.escape_distinct,
          ``FourColor.KempeChromogramMatching.recover,
          ``FourColor.GraphTraceAlignment.align] do
        unless seen.contains required do
          throwError m!"Missing complete four-cycle witness dependency: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected pinched four-cycle axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Pinched four-cycle audit: {roots.length} roots, {all.toList.length} \
    declarations, standard axioms only. Structural Gonthier/Emery chord \
    matching is retained; complete Four Colour existence, original repair \
    certificates, discharging and recursive colouring hypotheses are excluded. \
    The physical sphere refutes unrestricted attachment supply. Actual \
    diagonal admission, recursive closure and original-source reachability \
    of the fixture remain unproved."

#check FourColor.TwoTipPinchedRecognition.not_model_independent
#check FourColor.FourCycleShoreReconstruction.reconstruct
