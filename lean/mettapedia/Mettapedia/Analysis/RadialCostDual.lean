import Mettapedia.Analysis.RadialCost

/-!
# Bounded dual tests for the Huber cost

For the convention with full square below the cutoff, the optimizer
is the radial test already used in comparisons. Its distance from any
admissible test gives a lower bound for the duality gap. Applying the
cap only to a short sum leaves the long bilinear terms intact.
-/

set_option autoImplicit false
noncomputable section

open scoped RealInnerProductSpace

namespace Mettapedia.Analysis.RadialCost

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {t : ℝ}

theorem norm_clipped_test (ht : 0 ≤ t) (z : E) :
    ‖(clipped t ht).test z‖ = min ‖z‖ t := by
  rw [norm_test]
  change min ‖z‖ t / ‖z‖ * ‖z‖ = _
  rcases (norm_nonneg z).eq_or_lt with he|h
  · rw [← he,min_eq_left ht,mul_zero]
  · exact div_mul_cancel₀ _ h.ne'

theorem clipped_test_eq (ht : 0 ≤ t) {z : E} (hz : ‖z‖ ≤ t) :
    (clipped t ht).test z = z := by
  by_cases he : z = 0
  · simp [he]
  change (min ‖z‖ t / ‖z‖) • z = z
  rw [min_eq_left hz,div_self (norm_ne_zero_iff.mpr he),one_smul]

theorem clipped_exact (ht : 0 ≤ t) (z : E) :
    2*⟪(clipped t ht).test z,z⟫ - ‖(clipped t ht).test z‖^2 = huber t ‖z‖ := by
  rw [norm_clipped_test]
  rcases le_total ‖z‖ t with h|h
  · rw [clipped_test_eq ht h,min_eq_left h,huber_low h,real_inner_self_eq_norm_sq]
    ring
  rcases ht.eq_or_lt with he|hp
  · subst t
    rw [huber_high h,min_eq_right h]
    simp [test,clipped]
  rw [huber_high h,min_eq_right h,test,real_inner_smul_left,real_inner_self_eq_norm_sq]
  change 2*(min ‖z‖ t / ‖z‖ * ‖z‖^2) - t^2 = _
  rw [min_eq_right h]
  have hn := hp.trans_le h
  field_simp

/-- This lower bound is an equality on the whole unsaturated ball. -/
theorem clipped_gap (ht : 0 ≤ t) (z : E) {f : E} (hf : ‖f‖ ≤ t) :
    ‖f - (clipped t ht).test z‖^2 ≤ huber t ‖z‖ - 2*⟪f,z⟫ + ‖f‖^2 := by
  rw [norm_sub_sq_real,norm_clipped_test]
  by_cases h : ‖z‖ ≤ t
  · rw [clipped_test_eq ht h,huber_low h,min_eq_left h]
    exact le_of_eq (by ring)
  have hh : t < ‖z‖ := lt_of_not_ge h
  replace h := hh.le
  rw [huber_high h,min_eq_right h,test,inner_smul_right]
  change _ - 2*(min ‖z‖ t / ‖z‖ * ⟪f,z⟫) + t^2 ≤ _
  rw [min_eq_right h]
  have hi := (real_inner_le_norm f z).trans (mul_le_mul_of_nonneg_right hf (norm_nonneg _))
  have hz : 0 < ‖z‖ := ht.trans_lt hh
  have hw : 0 ≤ 1 - t/‖z‖ := sub_nonneg.mpr (div_le_one_of_le₀ h hz.le)
  have he : t / ‖z‖ * (t * ‖z‖) = t^2 := by field_simp
  linarith only [mul_le_mul_of_nonneg_left hi hw,he]


theorem huber_shift (ht : 0 ≤ t) (u v : E) :
    |huber t ‖u‖ - huber t ‖v‖| ≤ 2*t*‖u-v‖ := by
  have he (x y : E) : huber t ‖x‖ - huber t ‖y‖ ≤ 2*t*‖x-y‖ := by
    let f := (clipped t ht).test x
    have hf : ‖f‖ ≤ t := (norm_clipped_test ht x).trans_le (min_le_right _ _)
    have hh := (sq_nonneg _).trans (clipped_gap ht y hf)
    have hc : ⟪f,x-y⟫ ≤ t*‖x-y‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hf (norm_nonneg _))
    rw [inner_sub_right] at hc
    rw [← clipped_exact ht x]
    change 2*⟪f,x⟫ - ‖f‖^2 - huber t ‖y‖ ≤ _
    linarith only [hc,hh]
  rw [abs_sub_le_iff]
  exact ⟨he u v,by rw [norm_sub_rev]; exact he v u⟩

theorem huber_rescale {r : ℝ} (hr : 0 ≤ r) (z : E) :
    huber (r*t) ‖r • z‖ = r^2*huber t ‖z‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,huber,huber,← mul_sub]
  rw [show max (r*(‖z‖-t)) 0 = r*max (‖z‖-t) 0 from by rw [mul_max_of_nonneg _ _ hr,mul_zero]]
  ring

/-- Only the short contribution is passed through the nonlinear
test. The other argument is its full linear complement. -/
def splitCost (t : ℝ) (x y : E) := ‖x+y‖^2 - max (‖x‖-t) 0 ^2

theorem splitCost_eq (t : ℝ) (x y : E) :
    splitCost t x y = huber t ‖x‖ + 2*⟪x,y⟫ + ‖y‖^2 := by
  rw [splitCost,norm_add_sq_real,huber]
  ring

omit [InnerProductSpace ℝ E] in
theorem splitCost_low {x : E} (h : ‖x‖ ≤ t) (y : E) :
    splitCost t x y = ‖x+y‖^2 := by
  simp [splitCost,max_eq_right (sub_nonpos.mpr h)]

theorem splitCost_rescale {r : ℝ} (hr : 0 ≤ r) (x y : E) :
    splitCost (r*t) (r • x) (r • y) = r^2 * splitCost t x y := by
  rw [splitCost_eq,splitCost_eq,huber_rescale hr,real_inner_smul_left,inner_smul_right,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
  ring

/-- On the full set of rows the error made by keeping the bilinear
terms is relative to the field energy S, with no factor of volume. -/
theorem splitCost_relative {ι : Type*} (I : Finset ι) (x y : ι → E)
    {A δ S : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hx : ∑ i ∈ I, ‖x i‖^2 ≤ A*S) (hy : ∑ i ∈ I, ‖y i‖^2 ≤ δ^2*S) :
    |(∑ i ∈ I, splitCost t (x i) (y i)) - ∑ i ∈ I, huber t ‖x i‖| ≤
      (A+2)*δ*S := by
  rw [← Finset.sum_sub_distrib]
  apply le_of_mul_le_mul_left _ hd
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hd.le) ?_
  rw [Finset.mul_sum]
  have he (u v : E) :
      δ * |splitCost t u v - huber t ‖u‖| ≤ δ^2 * ‖u‖^2 + 2 * ‖v‖^2 := by
    rw [splitCost_eq,add_assoc,add_sub_cancel_left]
    have hi : |2*⟪u,v⟫ + ‖v‖^2| ≤ 2*(‖u‖*‖v‖) + ‖v‖^2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_nonneg (sq_nonneg ‖v‖)]
      exact add_le_add (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u v) (by norm_num))
        le_rfl
    linarith only [mul_le_mul_of_nonneg_left hi hd.le,sq_nonneg (δ*‖u‖-‖v‖),
      mul_le_mul_of_nonneg_right hd' (sq_nonneg ‖v‖)]
  refine (Finset.sum_le_sum fun i _ => he (x i) (y i)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg δ),hy]

end Mettapedia.Analysis.RadialCost
