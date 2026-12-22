import Mettapedia.GraphTheory.FourColor.CappedPortFaceIncidence
import Mettapedia.GraphTheory.FourColor.L0NativeMinimumPortBoundary

/-! # Actual native minimum shore cycles satisfy the cut-face budget

The two canonical simple port boundaries inject jointly into original
noncrossing incidences of touched faces. The exact two-crossing count
therefore bounds their combined length by the source-face excess, at most
four times the cut width when source faces have length at most six.
The actual cycles and their root-face observations are retained together.
This does not yet construct an inward cyclic cut.
-/

namespace Mettapedia.GraphTheory.FourColor.L0NativeMinimumPerimeter

open _root_.SimpleGraph SimpleGraphDartRotation InducedShoreRotation
open GoertzelV24OpenTangleComposition GoertzelV24PortTangleGluing
open L0SewnCircuitCount L0ShoreBoundary
open GoertzelV24FaceDualConnectedness GoertzelV24TwoEdgeCutMinimality
open GoertzelV24FaceOrbitIncidence GoertzelV24OrbitFaceTwoSided GoertzelV24OrbitFaceWalk
open GoertzelV24RotationSystemPrimalGraphBacking GoertzelV24RotationCutDartDecomposition
open GoertzelV24RotationSystemPrimalGeometryTransport
open GoertzelV24RetainedRegionBoundaryOrder GoertzelV24FourEdgeCutRetainedBridge
open L0NativeMinimumFaceCycles
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section GraphBacked

variable {W : Type} [Fintype W] [DecidableEq W]
    {G : _root_.SimpleGraph W} [DecidableRel G.Adj] (data : Data G) (side : Set W)

local instance graphEdges : Fintype G.edgeSet := G.fintypeEdgeSet

/-- A literal canonical shore cycle, with its original port incidences
and the actual capped face that selected its root retained together. -/
structure BoundaryCycle where
  outer : LiteralDart data side
  root : (G.induce side).Dart
  walk : (G.induce side).Walk root.fst root.fst
  cycle : walk.IsCycle
  darts : walk.darts = faceOrbitDarts (inducedData data side outer) root
  portFace : ∀ port : BoundaryDart data.toRotationSystem (· ∈ side),
    (retainedCappedFacePerm data.toRotationSystem (· ∈ side)).SameCycle port.val
      (RetainedShoreFaceReturn.internalEquiv data side ((dartEquiv data side).symm root)).val
  ports : ∀ port : BoundaryDart data.toRotationSystem (· ∈ side),
    ∃ d ∈ walk.darts, d.fst.val = port.val.val.fst
  edges : ∀ edge : (G.induce side).edgeSet,
    edge.val ∈ walk.edges ↔ edge ∈ orbitFaceBoundary
      (inducedData data side outer).toRotationSystem
      (dartOrbitFace (inducedData data side outer).toRotationSystem root)

theorem boundary_exists
    (sphere : BridgelessSphericalCubicMapData data.toRotationSystem)
    (connected : (G.induce side).Connected)
    (complement : (G.induce {v | v ∉ side}).Connected)
    (cyclic : HasCycleOnSide G (fun v => v ∈ side))
    (paths : ∀ d : (G.induce side).Dart,
      ((G.induce side).deleteEdges {d.edge}).Reachable d.fst d.snd)
    (reference : BoundaryDart data.toRotationSystem (· ∈ side)) :
    Nonempty (BoundaryCycle data side) := by
  obtain ⟨outer⟩ := exists_outer_of_cycle data side cyclic
  obtain ⟨root, walk, cycle, darts, portFace, ports, edges⟩ :=
    RetainedShoreFaceReturn.port_boundary_cycle_on_face data side outer
      sphere connected complement cyclic paths reference
  exact ⟨⟨outer, root, walk, cycle, darts, portFace, ports, edges⟩⟩

/-- The length is the number of actual internal occurrences in this
capped port face, not a projected edge count. -/
theorem BoundaryCycle.length_eq (boundary : BoundaryCycle data side)
    (port : BoundaryDart data.toRotationSystem (· ∈ side)) :
    boundary.walk.length = Fintype.card
      (CappedPortFaceIncidence.PortFaceInternal data.toRotationSystem (· ∈ side) port) := by
  have length := congrArg List.length boundary.darts
  rw [SimpleGraph.Walk.length_darts, length_faceOrbitDarts] at length
  have transport := RotationSystemExactTransport.faceOrbit_card
    (literal data side boundary.outer) (inducedData data side boundary.outer).toRotationSystem
    (dartEquiv data side) (dart_alpha data side boundary.outer) (dart_rho data side boundary.outer)
    ((dartEquiv data side).symm boundary.root)
  exact length.trans (transport.symm.trans
    (CappedPortFaceIncidence.port_face_card data side boundary.outer _ port (boundary.portFace port)))

end GraphBacked

section Native

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
    (O : OpenTangleData V I (Fin 6))

local instance sourceAdj : DecidableRel (rotationPrimalGraph (source O)).Adj := Classical.decRel _
local instance sourceEdges : Fintype (rotationPrimalGraph (source O)).edgeSet :=
  (rotationPrimalGraph (source O)).fintypeEdgeSet

/-- The same independently supplied native minimum has two actual simple
port-boundary cycles with joint length at most the exact source-face
excess and hence at most four times its cut width. -/
theorem minimum_perimeters_of_minimum
    (three : ThreeConnectedSource O (Equiv.refl (Fin 6)))
    (sphere : BridgelessSphericalCubicMapData (source O))
    (simple : Function.Injective (source O).endpoints)
    (lengths : ∀ d, ((source O).faceOrbit d).card ≤ 6)
    (cut : SmallCyclicEdgeCut (rotationPrimalGraph (source O)))
    (minimum : ∀ other : SmallCyclicEdgeCut (rotationPrimalGraph (source O)),
      cut.edgeCut.card ≤ other.edgeCut.card) :
      (cut.edgeCut.card = 3 ∨ cut.edgeCut.card = 4) ∧
      ∃ left : BoundaryCycle (sourceData O simple) {v | cut.side v},
        ∃ right : BoundaryCycle (sourceData O simple) {v | ¬ cut.side v},
          left.walk.length + right.walk.length ≤
            ∑ face ∈ CyclicCutFaceBudget.faces (sourceData O simple) cut,
              ((orbitFaceDarts (sourceData O simple).toRotationSystem face).card - 2) ∧
          (∑ face ∈ CyclicCutFaceBudget.faces (sourceData O simple) cut,
              ((orbitFaceDarts (sourceData O simple).toRotationSystem face).card - 2)) ≤
            4 * cut.edgeCut.card ∧
          (left.walk.length ≤ 2 * cut.edgeCut.card ∨
            right.walk.length ≤ 2 * cut.edgeCut.card) := by
  obtain ⟨size, inside, outside, outsidePaths, insidePaths⟩ :=
    L0NativeCyclicShoreGeometry.minimum_bridge_free_shores_of_minimum O three sphere simple cut minimum
  have insidePaths' : ∀ d : ((rotationPrimalGraph (source O)).induce {v | cut.side v}).Dart,
      (((rotationPrimalGraph (source O)).induce {v | cut.side v}).deleteEdges
        {d.edge}).Reachable d.fst d.snd := by
    unfold retainedCutGraph at insidePaths
    have sides : {v : V ⊕ Fin 4 | ¬ cut.compl.side v} = {v | cut.side v} := by
      ext v
      simp [SmallCyclicEdgeCut.compl]
    rw [sides] at insidePaths
    exact insidePaths
  let data := sourceData O simple
  have backed : BridgelessSphericalCubicMapData data.toRotationSystem :=
    RotationSystemExactTransport.mapClass (source O) data.toRotationSystem
      (primalDartEquiv (source O) simple) (Equiv.refl (V ⊕ Fin 4))
      (primalDartEquiv_alpha (source O) simple) (fun _ => rfl)
      (primalDartEquiv_rho (source O) simple) sphere
  have backedLengths (d : data.toRotationSystem.D) :
      (data.toRotationSystem.faceOrbit d).card ≤ 6 := by
    obtain ⟨x, rfl⟩ := (primalDartEquiv (source O) simple).surjective d
    rw [graphData_faceOrbit_card_eq]
    exact lengths x
  have positive : 0 < cut.edgeCut.card := by rcases size with h | h <;> omega
  obtain ⟨port⟩ := RetainedShoreFaceReturn.cut_ports_nonempty data cut positive
  obtain ⟨opposite⟩ := RetainedShoreFaceReturn.cut_ports_nonempty data cut.compl positive
  obtain ⟨left⟩ := boundary_exists data {v | cut.side v} backed inside outside
    cut.hinside_cycle insidePaths' port
  have complement :
      ((rotationPrimalGraph (source O)).induce {v | v ∉ ({v | ¬ cut.side v} : Set (V ⊕ Fin 4))}).Connected := by
    have sides : {v : V ⊕ Fin 4 | v ∉ ({v | ¬ cut.side v} : Set (V ⊕ Fin 4))} =
        {v | cut.side v} := by ext v; simp
    rw [sides]
    exact inside
  obtain ⟨right⟩ := boundary_exists data {v | ¬ cut.side v} backed outside complement
    cut.houtside_cycle outsidePaths opposite
  have comparison := CappedPortFaceIncidence.cut_port_dart_budget data backed cut inside outside port opposite
  have leftLength : left.walk.length = Fintype.card
      (CappedPortFaceIncidence.PortFaceInternal data.toRotationSystem cut.side port) :=
    (left.length_eq data _ port).trans (Fintype.card_congr (Equiv.refl _))
  have rightLength : right.walk.length = Fintype.card
      (CappedPortFaceIncidence.PortFaceInternal data.toRotationSystem (fun v => ¬ cut.side v) opposite) :=
    (right.length_eq data _ opposite).trans (Fintype.card_congr (Equiv.refl _))
  rw [← leftLength, ← rightLength] at comparison
  have two := GoertzelV24BridgelessFaceTwoSided.orbitFacesTwoSided_of_edgeBridgeFree
    data.toRotationSystem backed.spherical backed.primalConnected
    backed.vertexRotationCyclic backed.edgeBridgeFree
  have excess :=
    (CyclicCutFaceBudget.perimeter_budget data backed two backedLengths cut inside outside).2.2
  refine ⟨size, left, right, comparison, excess, ?_⟩
  have sumBound := comparison.trans excess
  omega

/-- An arbitrary given cut supplies an edge-cardinality minimum; the
same-cut geometric theorem then retains all its observations. -/
theorem minimum_perimeters
    (three : ThreeConnectedSource O (Equiv.refl (Fin 6)))
    (sphere : BridgelessSphericalCubicMapData (source O))
    (simple : Function.Injective (source O).endpoints)
    (lengths : ∀ d, ((source O).faceOrbit d).card ≤ 6)
    (given : SmallCyclicEdgeCut (rotationPrimalGraph (source O))) :
    ∃ cut : SmallCyclicEdgeCut (rotationPrimalGraph (source O)),
      (∀ other : SmallCyclicEdgeCut (rotationPrimalGraph (source O)),
        cut.edgeCut.card ≤ other.edgeCut.card) ∧
      (cut.edgeCut.card = 3 ∨ cut.edgeCut.card = 4) ∧
      ∃ left : BoundaryCycle (sourceData O simple) {v | cut.side v},
        ∃ right : BoundaryCycle (sourceData O simple) {v | ¬ cut.side v},
          left.walk.length + right.walk.length ≤
            ∑ face ∈ CyclicCutFaceBudget.faces (sourceData O simple) cut,
              ((orbitFaceDarts (sourceData O simple).toRotationSystem face).card - 2) ∧
          (∑ face ∈ CyclicCutFaceBudget.faces (sourceData O simple) cut,
              ((orbitFaceDarts (sourceData O simple).toRotationSystem face).card - 2)) ≤
            4 * cut.edgeCut.card ∧
          (left.walk.length ≤ 2 * cut.edgeCut.card ∨
            right.walk.length ≤ 2 * cut.edgeCut.card) := by
  obtain ⟨cut, minimum, _⟩ :=
    L0NativeCyclicCutLowerBound.minimum_cut_geometry O three sphere simple given
  exact ⟨cut, minimum, minimum_perimeters_of_minimum O three sphere simple lengths cut minimum⟩

end Native
end
end Mettapedia.GraphTheory.FourColor.L0NativeMinimumPerimeter
