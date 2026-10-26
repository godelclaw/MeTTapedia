import MettapediaFourColor.TernaryBranchingConsumers
import MettapediaFourColor.TernaryClosureMilestone
import MettapediaFourColor.OctahedralLoopComponents
import MettapediaFourColor.BranchingJunctionAudit
import Lean.Util.CollectAxioms

/-!
# Dependency audit of native branching closure and actual loop phases

The geometry is independent of colouring. The complete witnesses and
reconstruction are independent of noncolourability, the complete theorem
and original configuration certificates. Selected-field reconstruction
is kept distinct from an every-colouring repair contract.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let geometry := [``FourColor.IndependentVertexDeletion.connected,
    ``FourColor.JunctionBoundaryConnectivity.connected,
    ``FourColor.AlternatingCapCollapse.Data.projection,
    ``FourColor.AlternatingCapCollapse.Data.clusterData,
    ``FourColor.TernaryCapGeometry.free_attach,
    ``FourColor.TernaryCapContraction.connected,
    ``FourColor.TernaryCapContraction.data,
    ``FourColor.TernaryCapContraction.contraction_edge,
    ``FourColor.TernaryNativeHistory.first_strict,
    ``FourColor.TernaryNativeHistory.second_strict,
    ``FourColor.TernaryNativeHistory.native_steps,
    ``FourColor.TernaryNativeHistory.first_quotient,
    ``FourColor.TernaryNativeHistory.joint_quotient,
    ``FourColor.TernaryBranchingConsumers.first_vertices,
    ``FourColor.TernaryBranchingConsumers.mixed_vertices,
    ``FourColor.TernaryBranchingConsumers.continued_step_supplied,
    ``FourColor.OctahedralLoopComponents.loop_coordinates,
    ``FourColor.OctahedralLoopComponents.loop_injective,
    ``FourColor.OctahedralLoopComponents.loop_edges,
    ``FourColor.TernaryClosureMilestone.normalized_dart_balance]
  let constructive := [``FourColor.TernarySelectedBoundary.fixed,
    ``FourColor.TernaryNativeHistory.first_reconstructs,
    ``FourColor.TernaryNativeHistory.second_reconstructs,
    ``FourColor.TernaryNativeHistory.firstNativeField_proper,
    ``FourColor.TernaryNativeHistory.secondNativeField_proper,
    ``FourColor.TernaryBranchingConsumers.first_supplied,
    ``FourColor.TernaryBranchingConsumers.mixed_supplied,
    ``FourColor.OctahedralLoopPhases.baseField,
    ``FourColor.OctahedralLoopPhases.coherent,
    ``FourColor.OctahedralLoopPhases.selected,
    ``FourColor.OctahedralLoopPhases.selected_is_reconstruction_field,
    ``FourColor.OctahedralLoopPhases.independent_endpoint_fails,
    ``FourColor.OctahedralLoopComponents.component_exact,
    ``FourColor.OctahedralLoopComponents.components_disjoint,
    ``FourColor.OctahedralLoopComponents.shared_loop_phase,
    ``FourColor.TernaryClosureMilestone.compatible_native_caps,
    ``FourColor.TernaryClosureMilestone.compatible_native_collars,
    ``FourColor.TernaryClosureMilestone.terminal_supplied,
    ``FourColor.TernaryClosureMilestone.unbounded_native_sources]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete,
    `FourColor.P2Replay62, `FourColor.DiamondProfileData,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.Configurations, `FourColor.check_reducible_valid,
    `FourColor.check_reducible_valid_num, `FourColor.check_reducible_valid_at,
    `FourColor.reducible_all, `FourColor.MinimalExceptionalEmbedding,
    `FourColor.ReferenceEvenWheelExclusion, `FourColor.ReferenceJointWheelExclusion,
    `FourColor.Hypermap.MinimalCounterExample,
    `FourColor.ThetaWheelFiveSevenExample.baseColour,
    `FourColor.ThetaWheelFiveSevenExample.colouring,
    `FourColor.ThetaWheelSevenSevenExample.baseColour,
    `FourColor.ThetaWheelSevenSevenExample.colouring,
    `FourColor.JointWheelEightExample.baseColour,
    `FourColor.JointWheelEightExample.colouring,
    `FourColor.TwoChordCap.capField, `FourColor.TwoChordCap.coreField,
    (Name.str `Mettapedia.GraphTheory.FourColor.GoertzelV24TwoEdgeCutMinimality
      "GraphBackedVertexMinimalTaitCounterexample")]
  let geometricForbidden := [`FourColor.TwoChordReflectedModes,
    `FourColor.OctahedralJunctionSelection.coreValue,
    `FourColor.OctahedralJunctionSelection.colouring,
    `FourColor.OctahedralJunctionSelection.wheelField,
    `FourColor.OctahedralJunctionQuotient.smallerField,
    `FourColor.MixedCapFamily.repairs, `FourColor.InducedCoreReconstruction.reconstruct,
    `FourColor.JointVertexPhase, `FourColor.CapModeWitness,
    `FourColor.TernaryJunctionBoundary.witness, `FourColor.TernaryJunctionBoundary.openField,
    `FourColor.TernaryCapTree.witness, `FourColor.TernaryCapTree.colouring,
    `FourColor.TernarySelectedBoundary.fixed,
    `FourColor.TernaryNativeHistory.middleField,
    `FourColor.OctahedralLoopPhases.baseField,
    `FourColor.OctahedralLoopPhases.selected]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in geometry ++ constructive do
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
        if geometry.contains root && geometricForbidden.any (·.isPrefixOf name) then
          throwError m!"Colouring used by geometric root {root}: {name}"
        if let some info := env.find? name then
          todo := info.getUsedConstantsAsSet.toList ++ todo
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
  logInfo m!"Branching closure: {geometry.length} geometry roots; \
    {constructive.length} constructive and loop roots; {all.toList.length} declarations. \
    Standard axioms only; no complete theorem, reference minimality, \
    original configuration certificate or stored example colouring."
