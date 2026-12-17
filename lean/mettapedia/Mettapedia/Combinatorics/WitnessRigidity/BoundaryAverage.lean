import Mettapedia.Combinatorics.WitnessRigidity.StabilityScale

/-!
# Lifting centered affine readings through a pivot split

A conditional affine average extends off the branch. Subtracting
that average lifts any centered reading without changing its values
on the original branch.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


theorem average (p : Pivot f Y) (l : LinearForm g) :
    ∃ h, LinearForm h ∧ ∀ x, face (f*g) Y (x ∩ Y) = face f Y (x ∩ Y) * h x := by
  let h (x : Finset ι) := signed (f*g) Y (x ∩ Y) / face f Y ∅
  refine ⟨h,?_,?_⟩
  · refine ⟨face (f*g) Y ∅ * (face f Y ∅)⁻¹,
      fun i => if i ∈ Y then -(face (f*g) (Y.erase i) ∅ * (face f Y ∅)⁻¹) else 0,?_⟩
    intro x
    unfold h
    have o : Vanishes (f*g) (Y.card-1) := p.lower.mul_linear l
    rw [o.affine (Y := Y) (by omega) inter_subset_right,div_eq_mul_inv,sub_mul,
      sum_ite_mem x Y,sum_neg_distrib,sum_mul]
    exact sub_eq_add_neg _ _
  intro x
  have hn : (-1:F)^(x ∩ Y).card ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  unfold h
  rw [← p.lower.constant le_rfl inter_subset_right,signed,signed,
    mul_div_mul_left _ _ hn,mul_div_cancel₀ _ (p.face_ne inter_subset_right)]

theorem residual_cut (p : Pivot f (insert i Y)) (hi : i ∉ Y) (b : Bool) :
    (residualSpace f (insert i Y)).map (cut F i b) = residualSpace (cut F i b f) Y := by
  refine le_antisymm ((full f _).branch hi b) ?_
  rintro _ ⟨g,d,rfl⟩
  obtain ⟨h,l,e⟩ := average p d.linear
  refine ⟨f * (g-h),⟨_,⟨d.linear.sub l,?_⟩,rfl⟩,?_⟩
  · intro y hy
    change face (f*(g-h)) _ _ = _
    have eq (x) (hx : x ∩ insert i Y = y) : h x = h y := by
      have u := e x
      have v := e y
      rw [hx] at u
      rw [inter_eq_left.mpr hy] at v
      exact mul_left_cancel₀ (p.face_ne hy) (u.symm.trans v)
    have a := e y
    rw [inter_eq_left.mpr hy] at a
    rw [mul_sub]
    simp only [face,Pi.sub_apply,sum_sub_distrib,sub_eq_zero]
    rw [show (∑ x ∈ univ.filter (fun x => x ∩ insert i Y = y), (f*g) x) =
      face f (insert i Y) y * h y from a,face,sum_mul]
    exact sum_congr rfl fun x hx => by rw [Pi.mul_apply,eq x (mem_filter.mp hx).2]
  rw [cut_mul,mul_sub,sub_eq_self]
  funext x
  rw [Pi.mul_apply,cut_apply]
  by_cases a : onSide i b x
  · rw [ite_eq_left a]
    have w : face (cut F i b (f*g)) Y (x ∩ Y) = 0 := by
      rw [cut_mul]
      exact d.zero _ inter_subset_right
    rw [cut_face _ hi,ite_eq_right (fun k => hi (mem_inter.mp k).2)] at w
    have r : x ∩ insert i Y = if b then insert i (x ∩ Y) else x ∩ Y := by
      cases b <;> simp [onSide] at a
      · exact inter_insert_of_notMem a
      exact inter_insert_of_mem a
    rw [← r,e] at w
    rw [(mul_eq_zero.mp w).resolve_left (p.face_ne inter_subset_right),mul_zero,Pi.zero_apply]
  simp [a]

omit [Fintype ι] in
theorem cut_comm (f : Finset ι → F) (i j : ι) (b c : Bool) :
    cut F i b (cut F j c f) = cut F j c (cut F i b f) := by
  ext x
  simp only [cut_apply]
  split_ifs <;> rfl

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
