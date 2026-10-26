import MettapediaFourColor.OctahedralJunctionQuotient
import MettapediaFourColor.OctahedralJunctionCoordinates
import MettapediaFourColor.JointVertexPhase
import MettapediaFourColor.TernaryCapTree
import Lean.Util.CollectAxioms

/-!
# Geometry and joint witnesses of the octahedral junction

The constructive roots supply their colourings. The geometric roots use
no colouring or noncolourability premise. The simultaneous quotient here
is the normalized simple graph; the native carrier roots concern a single
disk contraction. The tree class has its own supplied colouring induction.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let geometry := [``FourColor.OctahedralJunctionMesh.certified,
    ``FourColor.OctahedralJunctionMesh.coordinate_enumeration,
    ``FourColor.OctahedralJunctionMesh.coordinates_injective,
    ``FourColor.OctahedralJunctionMesh.interior_incidence_exact,
    ``FourColor.PortedSphereAssembly.star_adjacent,
    ``FourColor.PortedSphereAssembly.face_cube,
    ``FourColor.PortedSphereAssembly.sphere,
    ``FourColor.PortedSphereAssembly.exact_map,
    ``FourColor.PortedSphereCluster.exterior_connected,
    ``FourColor.PortedSphereCluster.planar_and_faithful,
    ``FourColor.PortedSphereCluster.admissible,
    ``FourColor.PortedSphereCluster.strict_darts,
    ``FourColor.OctahedralJunctionQuotient.simultaneous_quotient,
    ``FourColor.OctahedralJunctionQuotient.source_sphere,
    ``FourColor.OctahedralJunctionQuotient.smaller_sphere,
    ``FourColor.OctahedralJunctionQuotient.first_native_geometry,
    ``FourColor.OctahedralJunctionQuotient.source_vertices,
    ``FourColor.OctahedralJunctionQuotient.smaller_vertices,
    ``FourColor.OctahedralJunctionQuotient.source_darts,
    ``FourColor.OctahedralJunctionQuotient.smaller_darts,
    ``FourColor.ConeCapTemplate.certified,
    ``FourColor.PortedSphereOpen.template_commutes,
    ``FourColor.PortedSphereOpen.half_triangles,
    ``FourColor.PortedSphereOpen.connected,
    ``FourColor.PortedSphereOpen.length_balance,
    ``FourColor.PortedSphereCap.certified,
    ``FourColor.PortedSphereCap.size,
    ``FourColor.TernaryJunctionBoundary.cap,
    ``FourColor.TernaryCapTree.cap,
    ``FourColor.TernaryCapTree.chain_size,
    ``FourColor.TernaryCapTree.sphere,
    ``FourColor.TernaryCapTree.chain_vertices]
  let positive := [``FourColor.TwoChordReflectedModes.capField,
    ``FourColor.TwoChordReflectedModes.reflected_signal,
    ``FourColor.TwoChordReflectedModes.boundary_profile,
    ``FourColor.TwoChordReflectedModes.annularField,
    ``FourColor.TwoChordReflectedModes.renamed_fixed,
    ``FourColor.OctahedralJunctionSelection.core_proper,
    ``FourColor.OctahedralJunctionSelection.equatorial_profile,
    ``FourColor.OctahedralJunctionSelection.colouring,
    ``FourColor.OctahedralJunctionQuotient.smallerField,
    ``FourColor.OctahedralJunctionQuotient.joint_reconstructs,
    ``FourColor.JointVertexPhase.proper_iff,
    ``FourColor.JointVertexPhase.phase_on_component,
    ``FourColor.JointVertexPhase.componentSwitch,
    ``FourColor.JointVertexPhase.incompatible_edge,
    ``FourColor.CapModeWitness.old,
    ``FourColor.TernaryJunctionBoundary.witness,
    ``FourColor.TernaryCapTree.witness,
    ``FourColor.TernaryCapTree.colouring,
    ``FourColor.TernaryCapTree.arbitrarily_many_junctions]
  let forbidden := [`sorryAx, `Lean.ofReduceBool, `FourColor.Bulk,
    `FourColor.fourColorTheorem, `FourColor.ClassicalAssembly,
    `FourColor.CompositionalComplete, `FourColor.WheelComplete,
    `FourColor.P2Replay62, `FourColor.DiamondProfileData,
    `FourColor.WheelRepairData, `FourColor.ExceptionalRepairData,
    `FourColor.check_reducible_valid, `FourColor.check_reducible_valid_num,
    `FourColor.check_reducible_valid_at, `FourColor.reducible_all,
    `FourColor.MinimalExceptionalEmbedding, `FourColor.ReferenceEvenWheelExclusion,
    `FourColor.ReferenceJointWheelExclusion, `FourColor.Hypermap.MinimalCounterExample,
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
    `FourColor.TernaryCapTree.witness, `FourColor.TernaryCapTree.colouring]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut all : NameSet := {}
  for root in geometry ++ positive do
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
  logInfo m!"Branching junction: {geometry.length} geometry roots; \
    {positive.length} constructive and phase roots; {all.toList.length} declarations. \
    Standard axioms only; no complete theorem, reference minimality, \
    original configuration certificate or stored example colouring."
