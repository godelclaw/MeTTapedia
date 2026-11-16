import MettapediaFourColor.FivePortPentagonSupport
import MettapediaFourColor.NativeFivePortRoles
import MettapediaFourColor.NativeFivePortColouringStep
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let roots := [``FourColor.FivePortLayerReflection.check_sound,
    ``FourColor.FivePortJointSupport.compatible_fields,
    ``FourColor.FivePortLayerWitness.fields_valid,
    ``FourColor.FivePortLayerWitness.classify,
    ``FourColor.FivePortLayerWitness.entry_witness,
    ``FourColor.FivePortBoundaryRebase.good_rebase,
    ``FourColor.FivePortLayerRegistration.supplied,
    ``FourColor.FivePortLayerCases.checked_of_form,
    ``FourColor.FivePortLayerTransport.uniform,
    ``FourColor.FivePortCycleTangle.layer_proper,
    ``FourColor.FivePortLayerComposition.extend_entry,
    ``FourColor.FivePortLayerComposition.good_extension,
    ``FourColor.FivePortPentagonSupport.good,
    ``FourColor.FivePortPentagonSupport.two_layers,
    ``FourColor.FivePortPentagonSupport.compatible_layered_caps,
    ``FourColor.NativeCycleCoordinates.coordinates,
    ``FourColor.NativeTenCycleRecognition.embedding,
    ``FourColor.NativeFivePortRoles.roles_card,
    ``FourColor.NativeFivePortRoles.five,
    ``FourColor.NativeFivePortRoles.bit_iff,
    ``FourColor.FivePortPositions.covers,
    ``FourColor.NativeFivePortInterfaces.outer_bijective,
    ``FourColor.NativeFivePortInterfaces.inner_bijective,
    ``FourColor.NativeTenCycleDarts.cycle,
    ``FourColor.NativeTenCycleDarts.native_covers,
    ``FourColor.NativeFivePortDarts.outward,
    ``FourColor.NativeFivePortDarts.inward,
    ``FourColor.FivePortOpenLayer.proper,
    ``FourColor.NativeFivePortSlab.slab,
    ``FourColor.NativeFivePortSlab.recovered_side,
    ``FourColor.FivePortSideSupport.preserves,
    ``FourColor.NativeFivePortColouringStep.step]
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
    if root == ``FourColor.FivePortPentagonSupport.compatible_layered_caps then
      for required in [``FourColor.FivePortLayerRegistration.supplied,
        ``FourColor.FivePortLayerReflection.check_sound,
        ``FourColor.FivePortLayerWitness.entry_witness,
        ``FourColor.FivePortLayerTransport.uniform,
        ``FourColor.FivePortLayerComposition.extend_entry,
        ``FourColor.FivePortPentagonSupport.primary_exists,
        ``Mettapedia.GraphTheory.FourColor.GoertzelV24PortTangleGluing.glueColoring,
        ``Mettapedia.GraphTheory.FourColor.CycleCap.coloringOf_isTait] do
        unless seen.contains required do
          throwError m!"Missing complete-field layer dependency: {required}"
    if root == ``FourColor.NativeTenCycleRecognition.embedding then
      unless seen.contains ``FourColor.FiveCutLayerBoundary.no_hidden_boundary_edges do
        throwError "Missing native boundary edge exhaustion"
    if root == ``FourColor.NativeFivePortRoles.five then
      for required in [``FourColor.NativeFivePortRoles.roles_card,
        ``FourColor.NativeFiveShorePatch.port_count,
        ``FourColor.ExactFivePeeling.port_unique] do
        unless seen.contains required do
          throwError m!"Missing actual native five-role dependency: {required}"
    if root == ``FourColor.NativeFivePortColouringStep.step then
      for required in [``FourColor.NativeFivePortSlab.slab,
        ``FourColor.NativeFivePortSlab.recovered_side,
        ``FourColor.NativeFivePortInterfaces.inner_bijective,
        ``FourColor.NativeFivePortInterfaces.outer_bijective,
        ``FourColor.NativeTenCycleDarts.native_covers,
        ``FourColor.FivePortSideSupport.preserves,
        ``FourColor.FivePortOpenLayer.proper,
        ``FourColor.FivePortLayerTransport.uniform,
        ``Mettapedia.GraphTheory.FourColor.TubeSlab.SlabOf.mem_sideSupport_inner'_of] do
        unless seen.contains required do
          throwError m!"Missing actual source-field dependency: {required}"
    for axiomName in (← liftCoreM <| collectAxioms root) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {root}: {axiomName}"
    logInfo m!"Audited {root}"
  logInfo m!"Joint five-port layers: {roots.length} roots; {all.toList.length} declarations. \
    Standard axioms only. Actual native layers preserve complete-field support. \
    Terminal supply and compatibility along the complete chain remain separate obligations."
