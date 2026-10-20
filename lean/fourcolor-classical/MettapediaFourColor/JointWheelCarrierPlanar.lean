import MettapediaFourColor.JointWheelCarrierConnected
import MettapediaFourColor.JointWheelFaceRank
import MettapediaFourColor.SphericalSixStarSupply
import MettapediaFourColor.EulerFaithfulQuotient

/-!
# A faithful planar carrier for simultaneous wheel contraction

Actual spherical Euler balance, disjoint connected fibres and their facial
rank bounds supply the joint Euler inequality. Connected geometric open
boundaries connect the common exterior and then the retained carrier.
Euler leaves exactly one node orbit per intended quotient vertex.
No minimal counterexample or colouring hypothesis enters this construction.
-/

namespace FourColor.JointWheelCarrierPlanar

open SimpleGraph MatchedWheelOccurrence JointWheelQuotient JointWheelExterior
open Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open ExceptionalOverlap

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Finite I]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  (rotation : SimpleGraphDartRotation.Data G) (tri : Triangular rotation)
  (sphere : SphericalSixStarSupply.Sphere G rotation)

include sphere

theorem face_dual_connected : (interiorDualGraph
    (orbitFaceBoundary rotation.toRotationSystem)
    (Finset.univ : Finset (OrbitFace rotation.toRotationSystem))).Connected := by
  apply GoertzelV24NonisolatedFaceDualConnectedness.orbitFaceInteriorDual_connected_of_vertexCovered
    rotation.toRotationSystem
    (GoertzelV24NonisolatedFaceDualConnectedness.vertexCovered_of_connected_simpleGraphData
      rotation sphere.connected)
  · rw [GoertzelV24SimpleGraphFaceDualConnectedness.rotationPrimalGraph_toRotationSystem_eq]
    exact sphere.connected
  · intro a b same
    exact (sphere.cyclic a.fst).2 rfl same.symm

theorem original_euler :
    cycleCount (QuotientDartGeometry.original rotation).edge + 2 =
      Nat.card V + cycleCount (QuotientDartGeometry.original rotation).face := by
  have darts := G.dart_card_eq_twice_card_edges
  have paired := (QuotientDartGeometry.original_plain rotation).card_eq
  rw [SimpleGraph.edgeFinset_card] at darts
  have edges : cycleCount (QuotientDartGeometry.original rotation).edge =
      Fintype.card G.edgeSet := by
    rw [Nat.card_eq_fintype_card] at paired
    omega
  have faces : cycleCount (QuotientDartGeometry.original rotation).face =
      Fintype.card (OrbitFace rotation.toRotationSystem) := Nat.card_eq_fintype_card
  rw [edges, faces, Nat.card_eq_fintype_card]
  have balance := sphere.euler
  omega

variable (P : I → MatchedWheelOccurrence.Data G) (separated : Separated P)

theorem euler_lower :
    cycleCount (QuotientDartGeometry.carrier rotation tri (quotient P separated)).edge + 2 ≤
      Nat.card (Vertex P separated) +
        cycleCount (QuotientDartGeometry.carrier rotation tri (quotient P separated)).face := by
  let : Fintype I := Fintype.ofFinite _
  have vertices := JointWheelRegionCounts.vertex_count P separated
  have edges := JointWheelRegionCounts.edge_count P separated rotation tri
  have faces := TriangleRestrictionFaceCount.cycle_count_balance
    (QuotientDartGeometry.original rotation).face
    (QuotientDartGeometry.triangular rotation tri)
    (QuotientDartGeometry.keep (quotient P separated))
  have rank := JointWheelFaceRank.summed_rank P separated rotation tri
    (face_dual_connected rotation sphere)
  have ambient := original_euler rotation sphere
  change cycleCount (QuotientDartGeometry.carrier rotation tri (quotient P separated)).face +
    Nat.card (JointWheelFaceRank.Removed P separated rotation) =
      cycleCount (QuotientDartGeometry.original rotation).face at faces
  omega

omit [Finite I] in
/-- Every intended label occurs on a retained original dart, including
each contracted wheel's distinct label. -/
theorem label_surjective : Function.Surjective
    (fun d : {d : G.Dart // QuotientDartGeometry.keep (quotient P separated) d} =>
      quotient P separated d.val.fst) := by
  classical
  intro w
  obtain ⟨x, rfl⟩ := quotient_surjective P separated w
  by_cases member : ∃ i, x ∈ (P i).cluster
  · obtain ⟨i, hi⟩ := member
    let d : G.Dart := ⟨((P i).petal 0, (P i).free 0), (P i).free_adj 0⟩
    have kept : QuotientDartGeometry.keep (quotient P separated) d := by
      change quotient P separated ((P i).petal 0) ≠ quotient P separated ((P i).free 0)
      rw [quotient_petal]
      exact (quotient_free_ne_hub P separated i 0).symm
    exact ⟨⟨d, kept⟩, (quotient_petal P separated i 0).trans
      ((quotient_eq_hub_iff P separated i x).mpr hi).symm⟩
  · have exterior : ∀ i, x ∉ (P i).cluster := by simpa only [not_exists] using member
    obtain ⟨d, base⟩ :=
      GoertzelV24NonisolatedFaceDualConnectedness.vertexCovered_of_connected_simpleGraphData
        rotation sphere.connected x
    change (d : G.Dart).fst = x at base
    have kept : QuotientDartGeometry.keep (quotient P separated) d := by
      intro same
      exact d.adj.ne (singleton_fibre P separated (by rw [base]; exact exterior) same)
    exact ⟨⟨d, kept⟩, congrArg (quotient P separated) base⟩

omit sphere [Fintype V] [DecidableEq V] [Finite I] [DecidableRel G.Adj] in
include rotation separated in
theorem exterior_nonempty : Nonempty (outside P) := by
  classical
  by_cases any : Nonempty I
  · let := any
    exact ⟨root P separated (Classical.choice any)⟩
  · refine ⟨⟨rotation.outer.fst, ?_⟩⟩
    intro i
    exact (any ⟨i⟩).elim

/-- The actual simultaneous operation is planar and represents every
quotient label by exactly one node orbit. Its hypotheses are geometric. -/
theorem planar_and_faithful (apart : NoCross P)
    (boundaries : ∀ i, (G.induce (boundary P i)).Connected) :
    (QuotientDartGeometry.carrier rotation tri (quotient P separated)).Planar ∧
      ∀ a b : {d : G.Dart // QuotientDartGeometry.keep (quotient P separated) d},
        (QuotientDartGeometry.carrier rotation tri (quotient P separated)).CNode a b ↔
          quotient P separated a.val.fst = quotient P separated b.val.fst := by
  have labels := label_surjective rotation sphere P separated
  have inhabited : Nonempty {d : G.Dart //
      QuotientDartGeometry.keep (quotient P separated) d} := by
    obtain ⟨d, _⟩ := labels (quotient P separated rotation.outer.fst)
    exact ⟨d⟩
  have exterior := JointWheelExterior.connected P separated apart sphere.connected boundaries
    (exterior_nonempty rotation P separated)
  have connected := JointWheelCarrierConnected.connected P separated rotation tri apart
    sphere.cyclic exterior inhabited
  exact EulerFaithfulQuotient.planar_and_faithful_of_lower
    (QuotientDartGeometry.carrier rotation tri (quotient P separated))
    (fun d => quotient P separated d.val.fst) (QuotientDartGeometry.label_node _ _ _)
    (QuotientDartGeometry.plain _ _ _) connected labels
    (euler_lower rotation tri sphere P separated)

end
end FourColor.JointWheelCarrierPlanar
