import Mettapedia.Combinatorics.WitnessRigidity.InteriorOrthogonal

/-!
# One more independent constraint per nonempty label
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


def masses (Y : Finset ι) : (Finset ι → F) →ₗ[F] (Finset ι → F) where
  toFun u := face u Y
  map_add' _ _ := funext fun _ => sum_add_distrib
  map_smul' _ _ := funext fun _ => by simp [face,mul_sum]

theorem slice_mass (f : Finset ι → F) (Y y x) :
    face (sliceAt Y y f) Y x = if x = y then face f Y y else 0 := by
  by_cases e : x = y
  · subst x
    rw [ite_eq_left rfl]
    exact sum_congr rfl fun _ hx => keep_eq (mem_filter.mp hx).2
  rw [ite_eq_right e]
  exact sum_eq_zero fun w hw => keep_off (by
    intro hy
    exact e ((mem_filter.mp hw).2.symm.trans hy))

theorem slice_orthogonal (f : Finset ι → F) (hy : y ⊆ Y) (ne : y ≠ ∅) :
    sliceAt Y y f ∈ orthogonalTo f Y := by
  refine ⟨fun x hx => ?_,fun g c => ?_⟩
  · obtain ⟨e,z⟩ := keep_ne.mp hx
    exact mem_filter.mpr ⟨mem_univ _,z,e.trans_ne ne⟩
  rw [← c.zero y hy,face,sum_filter]
  exact sum_congr rfl fun w _ => by by_cases e : w ∩ Y = y <;> simp [sliceAt,keep,e]

theorem masses_rank (p : Pivot f Y) :
    2^Y.card - 1 ≤ finrank F ((orthogonalTo f Y).map (masses Y)) := by
  let D := Y.powerset.erase ∅
  have size : D.card = 2^Y.card - 1 := by
    unfold D
    rw [card_erase_of_mem (mem_powerset.mpr (empty_subset _)),card_powerset]
  rw [← size]
  apply (interpolate_le _ ?_).1
  intro a
  let m (y : D) := (a y / face f Y y) • sliceAt Y y f
  refine ⟨_,⟨∑ y : D, m y,Submodule.sum_mem _ (fun y _ => ?_),rfl⟩,fun x => ?_⟩
  · obtain ⟨ne,hy⟩ := mem_erase.mp y.property
    exact Submodule.smul_mem _ _ (slice_orthogonal f (mem_powerset.mp hy) ne)
  rw [map_sum,Finset.sum_apply,sum_eq_single x]
  · have v := p.face_ne (mem_powerset.mp (mem_erase.mp x.property).2)
    unfold m
    rw [map_smul,Pi.smul_apply,smul_eq_mul]
    change a x / face f Y x * face (sliceAt Y x f) Y x = a x
    rw [slice_mass,ite_eq_left rfl,div_mul_cancel₀ _ v]
  · intro y _ yx
    unfold m
    rw [map_smul,Pi.smul_apply,smul_eq_mul]
    change a y / face f Y y * face (sliceAt Y y f) Y x = 0
    rw [slice_mass,ite_eq_right (fun k => yx (Subtype.ext k.symm)),mul_zero]
  simp

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
