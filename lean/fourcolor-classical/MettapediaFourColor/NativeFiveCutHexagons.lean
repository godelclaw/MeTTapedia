import MettapediaFourColor.NativeFiveCutLength

/-!
# An unfilled original five-cycle forces five actual hexagonal faces

The two supplied ten-cycle boundaries saturate the joint facial budget.
A touched pentagon would lower that budget by one. All five actual
transition faces are therefore hexagonal. Ring attachment classification
and finite peeling into terminal caps remain separate obligations.
-/
namespace FourColor.NativeFiveCutHexagons

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24RotationCutDartDecomposition
open L0NativeMinimumPerimeter NativeTriangularDual
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (rotation : Data G)
  (sphere : SphericalSixStarSupply.Sphere G rotation)
  (degrees : ∀ v, G.degree v = 5 ∨ G.degree v = 6)

local notation "R" => rotation.toRotationSystem
local notation "H" => graph rotation sphere
local notation "D" => data rotation sphere (NativeFiveSixDual.low degrees)
local instance dualAdj : DecidableRel (H).Adj := Classical.decRel _

include sphere degrees in
theorem boundary_sum_le_faces (cut : ExactSizedCyclicEdgeCut H 5)
    (left : BoundaryCycle D {f | cut.side f}) (right : BoundaryCycle D {f | ¬ cut.side f}) :
    left.walk.length+right.walk.length ≤ ∑ f ∈ ExactCutFaceBudget.faces D cut,
      ((orbitFaceDarts (D).toRotationSystem f).card-2) := by
  have leftCount := NativeFiveShorePatch.port_count rotation sphere degrees cut
  have rightCount := NativeFiveShorePatch.port_count rotation sphere degrees cut.compl
  obtain ⟨leftPort⟩ := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card (BoundaryDart (D).toRotationSystem cut.side) by
      rw [← Nat.card_eq_fintype_card,leftCount]
      decide)
  obtain ⟨rightPort⟩ := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card (BoundaryDart (D).toRotationSystem cut.compl.side) by
      rw [← Nat.card_eq_fintype_card,rightCount]
      decide)
  have comparison := NativeFiveCutBoundaries.port_budget rotation sphere degrees cut leftPort rightPort
  have leftRaw := left.length_eq D _ leftPort
  have rightRaw := right.length_eq D _ rightPort
  simp only [← Nat.card_eq_fintype_card] at leftRaw rightRaw
  have leftLength : left.walk.length = Nat.card
      (CappedPortFaceIncidence.PortFaceInternal (D).toRotationSystem cut.side leftPort) :=
    leftRaw.trans (Nat.card_congr (Equiv.refl _))
  have rightLength : right.walk.length = Nat.card
      (CappedPortFaceIncidence.PortFaceInternal (D).toRotationSystem (fun f => ¬ cut.side f) rightPort) :=
    rightRaw.trans (Nat.card_congr (Equiv.refl _))
  rw [leftLength,rightLength]
  simpa only [← Nat.card_eq_fintype_card] using comparison

include sphere degrees in
theorem hexagonal_faces (cut : ExactSizedCyclicEdgeCut H 5)
    (left : BoundaryCycle D {f | cut.side f}) (right : BoundaryCycle D {f | ¬ cut.side f})
    (leftTen : left.walk.length = 10) (rightTen : right.walk.length = 10) :
    ∀ f ∈ ExactCutFaceBudget.faces D cut, (orbitFaceDarts (D).toRotationSystem f).card = 6 := by
  have geometry := graph_geometry rotation sphere (NativeFiveSixDual.low degrees)
  have two := GoertzelV24BridgelessFaceTwoSided.orbitFacesTwoSided_of_edgeBridgeFree
    (D).toRotationSystem geometry.spherical geometry.primalConnected
    geometry.vertexRotationCyclic geometry.edgeBridgeFree
  have shores := induce_both_sides_connected_of_exactSized
    (NativeTriangularDual.connected rotation sphere)
    (NativeFiveSixDual.cyclic_five rotation sphere degrees) cut
  let S := ExactCutFaceBudget.faces D cut
  let cost (f : OrbitFace (D).toRotationSystem) := (orbitFaceDarts (D).toRotationSystem f).card-2
  have count : S.card = 5 := ExactCutFaceBudget.face_count D geometry two cut shores.1 shores.2
  have lower : 20 ≤ ∑ f ∈ S, cost f := by
    have bound := boundary_sum_le_faces rotation sphere degrees cut left right
    rw [leftTen,rightTen] at bound
    exact bound
  have kind (f : OrbitFace (D).toRotationSystem) :
      (orbitFaceDarts (D).toRotationSystem f).card = 5 ∨
      (orbitFaceDarts (D).toRotationSystem f).card = 6 := by
    obtain ⟨d,rfl⟩ := exists_dartOrbitFace_eq (D).toRotationSystem f
    rw [orbitFaceDarts_dartOrbitFace_eq_faceOrbit]
    exact NativeFiveSixDual.periods rotation sphere degrees d
  have costBound (f) : cost f ≤ 4 := by
    rcases kind f with five | six
    · simp [cost, five]
    · simp [cost, six]
  intro f member
  by_contra notSix
  have five := (kind f).resolve_right notSix
  have three : cost f = 3 := by simp [cost,five]
  have rest : (S.erase f).card = 4 := by
    rw [Finset.card_erase_of_mem member,count]
  have restBound : (∑ g ∈ S.erase f, cost g) ≤ 4*(S.erase f).card := by
    calc
      _ ≤ ∑ _g ∈ S.erase f, 4 := Finset.sum_le_sum (fun g _ => costBound g)
      _ = _ := by simp [Nat.mul_comm]
  have split := Finset.sum_erase_add S cost member
  rw [rest] at restBound
  rw [three] at split
  omega

include sphere degrees in
theorem unfilled_hexagonal_boundaries (C : cycleGraph 5 ↪g G)
    (unfilled : ¬ ∃ v : V, G.degree v = 5 ∧ ∀ i, G.Adj v (C i)) :
    ∃ cut : ExactSizedCyclicEdgeCut H 5,
      (∀ d : G.Dart, ((R).edgeOf d).val ∈ (NativeInducedFiveCut.walk C).edges ↔
        (cut.side (dartOrbitFace R d) ∧ ¬ cut.side (dartOrbitFace R d.symm)) ∨
        (cut.side (dartOrbitFace R d.symm) ∧ ¬ cut.side (dartOrbitFace R d))) ∧
      ∃ left : BoundaryCycle D {f | cut.side f},
        ∃ right : BoundaryCycle D {f | ¬ cut.side f},
          left.walk.length = 10 ∧ right.walk.length = 10 ∧
          ∀ f ∈ ExactCutFaceBudget.faces D cut, (orbitFaceDarts (D).toRotationSystem f).card = 6 := by
  obtain ⟨cut,separates,left,right,leftTen,rightTen⟩ :=
    NativeFiveCutLength.ten_boundaries rotation sphere degrees C unfilled
  exact ⟨cut,separates,left,right,leftTen,rightTen,
    hexagonal_faces rotation sphere degrees cut left right leftTen rightTen⟩

end
end FourColor.NativeFiveCutHexagons
