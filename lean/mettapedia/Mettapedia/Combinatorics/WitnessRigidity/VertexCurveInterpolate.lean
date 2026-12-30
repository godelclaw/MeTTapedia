import Mettapedia.Combinatorics.WitnessRigidity.VertexCurveConvex

/-!
# Interpolation through the last proper layer
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
open Finset Trigger Trigger.Filters
open scoped Classical

noncomputable section

variable {n k i j : ℕ} {a b x y u v t : ℝ}


theorem interpolate (hk : k ≤ n) (hl : 0 ≤ x) (hu : x ≤ mass n k 1) :
    ∃ j ≤ k, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = mass n j t := by
  induction k with
  | zero =>
    rw [mass_zero] at hu
    exact ⟨0,le_rfl,x,hl,hu,(mass_zero _ _).symm⟩
  | succ k ih =>
    by_cases h : x ≤ mass n k 1
    · obtain ⟨j,hj,t,ht⟩ := ih (by omega) h
      exact ⟨j,Nat.le_succ_of_le hj,t,ht⟩
    rw [mass_next] at h
    let m : ℝ := binomialSum n (k+1)
    let w : ℝ := n.choose (k+1)
    have hw : 0 < w := by unfold w; exact_mod_cast Nat.choose_pos hk
    have hm : m ≤ x := by simpa [mass,m] using le_of_not_ge h
    have hh : x ≤ m + w := by simpa [mass,m,w] using hu
    refine ⟨k+1,le_rfl,(x-m)/w,div_nonneg (sub_nonneg.mpr hm) hw.le,
      (div_le_iff₀ hw).mpr (by linarith),?_⟩
    change x = m + w * ((x-m)/w)
    rw [mul_div_cancel₀ _ hw.ne']
    ring

theorem on_segment (hk : k ≤ n) (ht : 0 ≤ t) (hu : t ≤ 1) :
    On n (mass n k t) (core n k t) := ⟨k,hk,t,ht,hu,rfl,rfl⟩

theorem exists_on (hl : 0 ≤ x) (hx : x ≤ 2^n) : ∃ y, On n x y := by
  obtain ⟨k,hk,t,ht,hu,rfl⟩ := interpolate (le_refl n) hl (by rwa [mass_top])
  exact ⟨_,on_segment hk ht hu⟩

theorem origin (n : ℕ) : On n 0 0 :=
  ⟨0,Nat.zero_le _,0,le_rfl,zero_le_one,(mass_zero _ _).symm,rfl⟩

theorem top (n : ℕ) : On n (2^n) (2^n - 1) := by
  refine ⟨n,le_rfl,1,zero_le_one,le_rfl,(mass_top _).symm,?_⟩
  cases n
  · simp
  exact (mass_full _).symm

theorem split_curve (hl : 0 ≤ x) (hx : x ≤ 2^(n+1)-1) (h : On (n+1) x y) :
    ∃ u v w, On n u v ∧ On n v w ∧ v ≤ u ∧ x = u+v ∧ y = v+w := by
  obtain ⟨k,hk,t,ht,hu,rfl⟩ := interpolate (Nat.le_succ n) hl (by rwa [mass_full])
  have ha := on_segment hk ht hu
  have he := h.unique (on_segment (Nat.le_succ_of_le hk) ht hu)
  cases k with
  | zero =>
    exact ⟨_,_,_,ha,origin n,core_le ht hu _ _,pascal _ _ _,by simp [he]⟩
  | succ k =>
    exact ⟨_,_,_,ha,on_segment (Nat.le_of_succ_le hk) ht hu,
      core_le ht hu _ _,pascal _ _ _,he.trans (pascal_core _ _ _)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.VertexCurve
