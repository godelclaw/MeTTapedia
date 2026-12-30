import Mettapedia.Combinatorics.WitnessRigidity.AnchorOrderDichotomy

/-!
# Protection of cycle signs by distinct powers
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
open Finset CrossRead AnchorGraph
open scoped Classical

noncomputable section

open scoped BigOperators

open Filter Topology SpokeFit PatternRate

variable {X Y K : Type*} {R : X → X → Prop} {c : X → X → ℝ} {a b n m : ℕ}


variable {H I : Type*}

def SameSign (a b : ℝ) :=
  (a < 0 ∧ b < 0) ∨ (a = 0 ∧ b = 0) ∨ (0 < a ∧ 0 < b)

theorem signed_sum [Fintype I] [Nonempty I] {e : I → ℕ} (he : Function.Injective e)
    {w : I → ℤ} (hw : ∀ i, |w i| = 2^e i) : ∑ i, w i ≠ 0 := by
  obtain ⟨z,_,hz⟩ := exists_min_image univ e univ_nonempty
  have hd : (2:ℤ)^(e z+1) ∣ ∑ i ∈ univ.erase z, w i := by
    refine Finset.dvd_sum fun i hi => ?_
    have hl := lt_of_le_of_ne (hz i (mem_univ i)) (fun h => (mem_erase.mp hi).1 (he h.symm))
    have hg : (2:ℤ)^(e z+1) ∣ |w i| := (hw i).symm ▸ pow_dvd_pow (2:ℤ) hl
    simpa using hg
  intro hh
  rw [← add_sum_erase _ _ (mem_univ z)] at hh
  have h : (2:ℤ)^(e z+1) ∣ |w z| := by
    have hu := eq_neg_of_add_eq_zero_left hh
    rw [hu,abs_neg]
    simpa using hd
  rw [hw,pow_succ] at h
  obtain ⟨b,hb⟩ := h
  rw [mul_assoc] at hb
  have hz' : (1:ℤ) = 2*b :=
    mul_left_cancel₀ (by positivity : (2:ℤ)^(e z) ≠ 0) (by rwa [mul_one])
  omega

theorem signed_cost {N A x y : ℝ} (hN : 0 ≤ N) (hA : 0 ≤ A)
    (hx : |x| ≤ N*A) (hy : |y| ≤ N*A) {z : ℤ} (hz : z ≠ 0) :
    SameSign (x+(N*A+1)*z) (y+(N*A+1)*z) := by
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have hp : 0 < N*A+1 := by positivity
  rcases lt_or_gt_of_ne hz with h|h
  · have hh : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    have hl := mul_le_mul_of_nonneg_left hh hp.le
    exact .inl ⟨by linarith,by linarith⟩
  have hh : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have hl := mul_le_mul_of_nonneg_left hh hp.le
  exact .inr (.inr ⟨by linarith,by linarith⟩)
end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorOrder
