/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic interpolation at a stationary endpoint

A third derivative bound controls the error of interpolating the two
endpoints in the squared parameter. The error vanishes linearly at
the upper endpoint, as required for small inward deformations.
-/

open Set
set_option autoImplicit false

namespace Mettapedia.Analysis.QuadraticInterpolation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- With zero initial velocity, the quadratic interpolant through the
two endpoint values differs from the curve by at most three times the
third derivative bound times the distance to the upper endpoint. -/
theorem norm_sub_quadratic_interpolant_le {f f₁ f₂ f₃ : ℝ → E} {s B : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hB : 0 ≤ B) (hzero : f₁ 0 = 0)
    (h₀ : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (f₁ x) x)
    (h₁ : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f₁ (f₂ x) x)
    (h₂ : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f₂ (f₃ x) x)
    (h₃ : ∀ x ∈ Icc (0 : ℝ) 1, ‖f₃ x‖ ≤ B) :
    ‖f s - f 0 - s ^ 2 • (f 1 - f 0)‖ ≤ 3 * B * (1 - s) := by
  have haccel (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : ‖f₂ x - f₂ 0‖ ≤ B :=
    (norm_image_sub_le_of_norm_deriv_le_segment'
      (fun y hy ↦ (h₂ y hy).hasDerivWithinAt)
      (fun y hy ↦ h₃ y (Ico_subset_Icc_self hy)) x hx).trans (by
        rw [sub_zero]
        exact mul_le_of_le_one_right hB hx.2)
  have hvel (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : ‖f₁ x - x • f₂ 0‖ ≤ B := by
    have hv (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt (fun t ↦ f₁ t - t • f₂ 0)
          (f₂ y - f₂ 0) (Icc (0 : ℝ) 1) y := by
      have hh : HasDerivAt (fun t : ℝ ↦ t • f₂ 0) (f₂ 0) y := by
        simpa only [id_eq, one_smul] using (hasDerivAt_id y).smul_const (f₂ 0)
      exact ((h₁ y hy).sub hh).hasDerivWithinAt
    have hh := norm_image_sub_le_of_norm_deriv_le_segment' hv
      (fun y hy ↦ haccel y (Ico_subset_Icc_self hy)) x hx
    simp only [hzero, zero_smul, sub_zero] at hh
    exact hh.trans (mul_le_of_le_one_right hB hx.2)
  have hquad (q : E) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun y ↦ f y - y ^ 2 • q)
        (f₁ x - (2 * x) • q) (Icc (0 : ℝ) 1) x := by
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 • q) ((2 * x) • q) x := by
      simpa using ((hasDerivAt_id x).fun_pow 2).smul_const q
    exact ((h₀ x hx).sub hsq).hasDerivWithinAt
  let a := (1 / 2 : ℝ) • f₂ 0
  have hhalf (x : ℝ) : (2 * x) • a = x • f₂ 0 := by
    rw [show a = (1 / 2 : ℝ) • f₂ 0 from rfl, smul_smul]
    congr 1
    ring
  have hsecant : ‖a - (f 1 - f 0)‖ ≤ B := by
    rw [norm_sub_rev]
    have hh := norm_image_sub_le_of_norm_deriv_le_segment_01' (hquad a)
      (fun x hx ↦ by rw [hhalf]; exact hvel x (Ico_subset_Icc_self hx))
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), one_pow, zero_smul, one_smul,
      sub_zero, sub_right_comm] using hh
  have htotal (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      ‖f₁ x - (2 * x) • (f 1 - f 0)‖ ≤ 3 * B := by
    have he :
        f₁ x - (2 * x) • (f 1 - f 0) =
          (f₁ x - x • f₂ 0) + (2 * x) • (a - (f 1 - f 0)) := by
      simp only [smul_sub, hhalf]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    have hx₂ : 0 ≤ 2 * x := mul_nonneg (by norm_num) hx.1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hx₂]
    have hm := mul_le_mul_of_nonneg_left hsecant hx₂
    have hc := mul_le_mul_of_nonneg_right hx.2 hB
    nlinarith only [hvel x hx, hm, hc]
  have hh := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (hquad (f 1 - f 0)) htotal (right_mem_Icc.mpr zero_le_one) hs
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hs.2)] at hh
  have he :
      (f s - s ^ 2 • (f 1 - f 0)) - (f 1 - (1 : ℝ) ^ 2 • (f 1 - f 0)) =
        f s - f 0 - s ^ 2 • (f 1 - f 0) := by
    simp only [one_pow, one_smul]
    abel
  simpa only [he, neg_sub] using hh

end Mettapedia.Analysis.QuadraticInterpolation
