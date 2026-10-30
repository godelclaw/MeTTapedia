import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# First moments and exponential source bounds

Integrability and the exact first moment on the positive half-line.
An exponential source also pays a linear insertion above a prescribed
threshold, with half of its exponent reserved for the threshold price.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.Analysis.ExponentialMoments

open MeasureTheory

theorem integrableOn_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ x * Real.exp (-(a * x))) (Set.Ioi 0) := by
  have hi : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x) (Set.Ioi 0) := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] using
      Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 2)
  have hc := (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ ↦ Real.exp (-x) * x) 0 ha).mpr
    (by simpa using hi)
  have he : (fun x : ℝ ↦ x * Real.exp (-(a * x))) =
      (fun x : ℝ ↦ (1 / a) * (Real.exp (-(a * x)) * (a * x))) := by
    funext x
    field_simp
  rw [he]
  exact hc.const_mul _

theorem integral_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    (∫ x : ℝ in Set.Ioi 0, x * Real.exp (-(a * x))) = 1 / a ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 2) ha
  norm_num [Real.Gamma_nat_eq_factorial] at h
  simpa [one_div_pow] using h

/-- A linear insertion uses half the exponent; the other half pays its
threshold. No sign or boundedness assumption on the insertion is needed. -/
theorem le_exponential_source_above {x a t : ℝ} (ht : 0 < t) (ha : a ≤ x) :
    x ≤ (2 / t) * Real.exp (-(t * a) / 2) * Real.exp (t * x) := by
  have hlin : t * x / 2 ≤ Real.exp (t * x / 2) := by
    linarith [Real.add_one_le_exp (t * x / 2)]
  have hx := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ 2 / t)
  have he : (2 / t) * (t * x / 2) = x := by field_simp
  rw [he] at hx
  have hs : Real.exp (t * x / 2) ≤ Real.exp (-(t * a) / 2) * Real.exp (t * x) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left ha ht.le]
  exact hx.trans ((mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 / t)).trans_eq
    (by ring))

end Mettapedia.Analysis.ExponentialMoments
