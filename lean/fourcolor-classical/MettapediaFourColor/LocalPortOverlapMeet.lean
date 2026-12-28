import MettapediaFourColor.LocalPortOverlapFamily

/-!
# Skip an intermediate cut by counting the components of an intersection
-/
namespace FourColor.Augment.Local.Port.Dual.Overlap
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided GoertzelV24TwoDefectParity
open Height.Flood Moment.Chamber Moment.Chamber.Layer Moment.Chamber.Layer.Batch
open Moment.Chamber.SideBit.Junction
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} {sph : BridgelessSphericalCubicMapData D.toRotationSystem}
  (g : Geometry G) {H K : SimpleGraph (Face D)} {a b c : Face D → F2}

def Joint (D : Data G) (H K : SimpleGraph (Face D)) (a b : Face D → F2) :=
  EvenParts (available D H a ⊓ available D K b)

theorem two_free (D : Data G) (H K : SimpleGraph (Face D)) :
    free D (H ⊔ K) = free D H ⊓ free D K := by
  ext i j
  constructor
  · rintro ⟨e,h⟩
    exact ⟨⟨e,fun t => h (.inl t)⟩,⟨e,fun t => h (.inr t)⟩⟩
  rintro ⟨⟨e,h⟩,⟨_,k⟩⟩
  exact ⟨e,fun t => t.elim h k⟩

include g in
theorem joint_iff (fits : H ≤ dual D sph) (fits' : K ≤ dual D sph) :
    Joint D H K a b ↔ ∃ c, Batch.Together H a c ∧ Batch.Together K c b := by
  unfold Joint available
  have fit : Layer.graph H a ⊔ Layer.graph K b ≤ dual D sph :=
    sup_le (fun _ _ h => fits h.1) (fun _ _ h => fits' h.1)
  rw [← two_free,← split_iff g fit]
  apply exists_congr
  intro c
  constructor
  · intro h
    exact ⟨fun _ _ e r => h (.inl ⟨e,r⟩),fun _ _ e r t => h (.inr ⟨e,t⟩) r⟩
  rintro ⟨s,t⟩ i j e
  exact e.elim (fun h => s h.1 h.2) (fun h => t.symm h.1 h.2)

abbrev Meet (D : Data G) (H : SimpleGraph (Face D)) := Joint D H H

include g in
theorem step (fits : H ≤ dual D sph) (ok : Batch.Together H a b) : Meet D H a b := by
  apply (joint_iff g fits fits).mpr
  refine ⟨a + b,?_,?_⟩
  · intro x y e r
    simp only [Pi.add_apply,r,ne_eq,add_right_inj]
    exact ok e r
  intro x y e r t
  apply ok.symm e t
  simpa only [Pi.add_apply,t,add_left_inj] using r

include g in
theorem path_iff (fits : H ≤ dual D sph) :
    Batch.Path H a b ↔ Relation.ReflTransGen (Meet D H) a b := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail (step g fits e)
  intro h
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨_,r,t⟩ := (joint_iff g fits fits).mp e
    exact (ih.tail r).tail t

end
end FourColor.Augment.Local.Port.Dual.Overlap
