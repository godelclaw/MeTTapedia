import MettapediaFourColor.DartFaceStokes
import MettapediaFourColor.EulerianDartGeometry

/-! Exact three-dart facial curls in a native triangular sphere. -/
namespace FourColor.TriangularFaceCurl

open Mettapedia.GraphTheory.FourColor GoertzelV24FaceOrbitIncidence
open EulerianSphere EulerianDartGeometry

noncomputable section
attribute [local instance] Classical.propDecidable

variable {V E A : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [AddCommGroup A] (R : RotationSystem V E) (geometry : Geometry R)

include geometry

theorem darts (d : R.D) : orbitFaceDarts R (dartOrbitFace R d) =
    {d,R.phi d,R.phi (R.phi d)} := by
  have first : d ≠ R.phi d := (face_not_fixed R d).symm
  have last : d ≠ R.phi (R.phi d) := by
    intro same
    have moved := congrArg R.phi same
    rw [triangular R geometry d] at moved
    exact face_not_fixed R d moved
  have middle : R.phi d ≠ R.phi (R.phi d) := by
    intro same
    exact first (R.phi.injective same)
  have subset : ({d,R.phi d,R.phi (R.phi d)} : Finset R.D) ⊆
      orbitFaceDarts R (dartOrbitFace R d) := by
    intro e member
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl <;>
      simp only [mem_orbitFaceDarts_iff,dartOrbitFace_phi_eq]
  have card : ({d,R.phi d,R.phi (R.phi d)} : Finset R.D).card = 3 := by
    have absent : d ∉ ({R.phi d,R.phi (R.phi d)} : Finset R.D) := by
      simp only [Finset.mem_insert,Finset.mem_singleton,first,last,or_self,not_false_eq_true]
    rw [Finset.card_insert_of_notMem absent,Finset.card_pair middle]
  exact (Finset.eq_of_subset_of_card_le subset (by rw [geometry.triangles,card])).symm

theorem curl (w : R.D → A) (d : R.D) :
    DartFaceStokes.curl R w (dartOrbitFace R d) =
      w d + w (R.phi d) + w (R.phi (R.phi d)) := by
  have first : d ≠ R.phi d := (face_not_fixed R d).symm
  have last : d ≠ R.phi (R.phi d) := by
    intro same
    have moved := congrArg R.phi same
    rw [triangular R geometry d] at moved
    exact face_not_fixed R d moved
  have middle : R.phi d ≠ R.phi (R.phi d) := by
    intro same
    exact first (R.phi.injective same)
  rw [DartFaceStokes.curl,darts R geometry d]
  have absent : d ∉ ({R.phi d,R.phi (R.phi d)} : Finset R.D) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,first,last,or_self,not_false_eq_true]
  rw [Finset.sum_insert absent,Finset.sum_pair middle,add_assoc]

end
end FourColor.TriangularFaceCurl
