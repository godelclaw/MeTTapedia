/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Second response in a squared parameter

In the second derivative after composition with the square root, the
terms from the first and second derivatives occur as a single difference.
Vanishing odd derivatives at the origin bound this difference to third
order. This is the cancellation used for symmetric shrinking domains.
-/

open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false

namespace Mettapedia.Analysis.EvenSquareResponse

/-- The two terms in the second derivative share a cubic denominator. -/
theorem deriv_deriv_comp_sqrt {f : ℝ → ℝ} {u : ℝ}
    (hu : 0 < u) (hf : ContDiffAt ℝ 2 f (Real.sqrt u)) :
    deriv (deriv (fun y ↦ f (Real.sqrt y))) u =
      (Real.sqrt u * deriv (deriv f) (Real.sqrt u) - deriv f (Real.sqrt u)) /
        (4 * (Real.sqrt u) ^ 3) := by
  have he : deriv (fun y ↦ f (Real.sqrt y)) =ᶠ[𝓝 u]
      (fun y ↦ deriv f (Real.sqrt y) / (2 * Real.sqrt y)) := by
    have hc : ContinuousAt Real.sqrt u := Real.continuous_sqrt.continuousAt
    filter_upwards [Ioi_mem_nhds hu, hc.tendsto.eventually (hf.eventually (by norm_num))]
      with y hy hfy
    have hdy := ((hfy.differentiableAt (by norm_num)).hasDerivAt.comp y
      (Real.hasDerivAt_sqrt hy.ne')).deriv
    change deriv (fun z ↦ f (Real.sqrt z)) y = _ at hdy
    simpa only [div_eq_mul_inv, one_mul] using hdy
  rw [he.deriv_eq]
  have hs := Real.hasDerivAt_sqrt hu.ne'
  have hd := ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hsq := (Real.sqrt_pos.2 hu).ne'
  have hh := ((hd.comp u hs).div (hs.const_mul 2) (mul_ne_zero (by norm_num) hsq)).deriv
  change deriv (fun y ↦ deriv f (Real.sqrt y) / (2 * Real.sqrt y)) u = _ at hh
  rw [hh]
  simp only [Function.comp_def]
  field_simp [hsq]
  ring

/-- The signed numerator cancels to third order when the first and third
derivatives vanish at zero. -/
theorem abs_mul_second_sub_first_le {f₁ f₂ f₃ f₄ : ℝ → ℝ} {x B : ℝ}
    (hx : 0 ≤ x) (h₁₀ : f₁ 0 = 0) (h₃₀ : f₃ 0 = 0)
    (h₁ : ∀ y ∈ Icc 0 x, HasDerivAt f₁ (f₂ y) y)
    (h₂ : ∀ y ∈ Icc 0 x, HasDerivAt f₂ (f₃ y) y)
    (h₃ : ∀ y ∈ Icc 0 x, HasDerivAt f₃ (f₄ y) y)
    (h₄ : ∀ y ∈ Icc 0 x, |f₄ y| ≤ B) :
    |x * f₂ x - f₁ x| ≤ B * x ^ 3 / 3 := by
  have hthird (y : ℝ) (hy : y ∈ Icc 0 x) : |f₃ y| ≤ B * y := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun z hz ↦ (h₃ z hz).hasDerivWithinAt)
      (fun z hz ↦ by simpa only [Real.norm_eq_abs] using h₄ z (Ico_subset_Icc_self hz)) y hy
    simpa only [h₃₀, sub_zero, Real.norm_eq_abs] using h
  let k (s : ℝ) := s * f₂ s - f₁ s
  let a (s : ℝ) := B * s ^ 3 / 3
  have hk (y : ℝ) (hy : y ∈ Icc 0 x) : HasDerivAt k (y * f₃ y) y := by
    exact (((hasDerivAt_id y).mul (h₂ y hy)).sub (h₁ y hy)).congr_deriv (by
      dsimp
      ring)
  have ha (y : ℝ) : HasDerivAt a (B * y ^ 2) y := by
    exact (((hasDerivAt_id y).fun_pow 3).const_mul B |>.div_const 3).congr_deriv (by
      norm_num
      ring)
  have hupper : MonotoneOn (fun y ↦ a y - k y) (Icc 0 x) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
    · exact fun y hy ↦ ((ha y).sub (hk y hy)).continuousAt.continuousWithinAt
    · exact fun y hy ↦ ((ha y).sub (hk y (interior_subset hy))).hasDerivWithinAt
    · intro y hy
      have hy' := interior_subset hy
      have h := mul_le_mul_of_nonneg_left (le_abs_self (f₃ y) |>.trans (hthird y hy')) hy'.1
      nlinarith only [h]
  have hlower : MonotoneOn (fun y ↦ a y + k y) (Icc 0 x) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
    · exact fun y hy ↦ ((ha y).add (hk y hy)).continuousAt.continuousWithinAt
    · exact fun y hy ↦ ((ha y).add (hk y (interior_subset hy))).hasDerivWithinAt
    · intro y hy
      have hy' := interior_subset hy
      have h := mul_le_mul_of_nonneg_left ((neg_le_abs (f₃ y)).trans (hthird y hy')) hy'.1
      nlinarith only [h]
  have hU := hupper (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  have hL := hlower (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  simp [a, k, h₁₀] at hU hL
  exact abs_le.2 ⟨by linarith only [hL], by linarith only [hU]⟩

/-- Relative derivative bounds in an even coordinate give relative first
and second response bounds in the squared coordinate. -/
theorem relative_response {f f₁ f₂ f₃ f₄ : ℝ → ℝ} {z Q : ℝ}
    (hz : 0 < z) (hQ : 0 < Q) (hp : ∀ y ∈ Icc 0 z, 0 < f y)
    (h₁₀ : f₁ 0 = 0) (h₃₀ : f₃ 0 = 0)
    (h₀ : ∀ y ∈ Icc 0 z, HasDerivAt f (f₁ y) y)
    (h₁ : ∀ y ∈ Icc 0 z, HasDerivAt f₁ (f₂ y) y)
    (h₂ : ∀ y ∈ Icc 0 z, HasDerivAt f₂ (f₃ y) y)
    (h₃ : ∀ y ∈ Icc 0 z, HasDerivAt f₃ (f₄ y) y)
    (hr₁ : ∀ y ∈ Icc 0 z, |f₁ y| ≤ Q * f y)
    (hr₂ : ∀ y ∈ Icc 0 z, |f₂ y| ≤ Q ^ 2 * f y)
    (hr₄ : ∀ y ∈ Icc 0 z, |f₄ y| ≤ Q ^ 4 * f y) :
    |f₁ z / (2 * z)| ≤ 3 * Q ^ 2 * f z / 2 ∧
      |(z * f₂ z - f₁ z) / (4 * z ^ 3)| ≤ Q ^ 4 * f z / 2 := by
  have hzz := right_mem_Icc.mpr hz.le
  have hfz := hp z hzz
  have hd₁ : (0 : ℝ) < 2 * z := by positivity
  have hd₂ : (0 : ℝ) < 4 * z ^ 3 := by positivity
  simp only [abs_div, abs_of_pos hd₁, abs_of_pos hd₂, div_le_iff₀ hd₁, div_le_iff₀ hd₂]
  by_cases hsmall : Q * z ≤ 1
  · have hex (y : ℝ) (hy : y ∈ Icc 0 z) :
        HasDerivAt (fun s ↦ f s * Real.exp (Q * s))
          ((f₁ y + Q * f y) * Real.exp (Q * y)) y := by
      exact ((h₀ y hy).mul ((hasDerivAt_id y).const_mul Q).exp).congr_deriv (by
        dsimp
        ring)
    have hmono : MonotoneOn (fun s ↦ f s * Real.exp (Q * s)) (Icc 0 z) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 z)
      · exact fun y hy ↦ (hex y hy).continuousAt.continuousWithinAt
      · exact fun y hy ↦ (hex y (interior_subset hy)).hasDerivWithinAt
      · intro y hy
        have h := (neg_le_abs (f₁ y)).trans (hr₁ y (interior_subset hy))
        exact mul_nonneg (by linarith only [h]) (Real.exp_pos _).le
    have hmass (y : ℝ) (hy : y ∈ Icc 0 z) : f y ≤ 3 * f z := calc
      f y ≤ f y * Real.exp (Q * y) :=
        le_mul_of_one_le_right (hp y hy).le (Real.one_le_exp (mul_nonneg hQ.le hy.1))
      _ ≤ f z * Real.exp (Q * z) := hmono hy hzz hy.2
      _ ≤ 3 * f z := by
        rw [mul_comm 3]
        exact mul_le_mul_of_nonneg_left
          ((Real.exp_le_exp.mpr hsmall).trans Real.exp_one_lt_three.le) hfz.le
    have hfirst := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun y hy ↦ (h₁ y hy).hasDerivWithinAt)
      (C := 3 * Q ^ 2 * f z)
      (fun y hy ↦ by
        have hy' := Ico_subset_Icc_self hy
        rw [Real.norm_eq_abs]
        exact (hr₂ y hy').trans (by
          have h := mul_le_mul_of_nonneg_left (hmass y hy') (sq_nonneg Q)
          linarith only [h])) z hzz
    rw [h₁₀, sub_zero, Real.norm_eq_abs, sub_zero] at hfirst
    have hsecond := abs_mul_second_sub_first_le hz.le h₁₀ h₃₀ h₁ h₂ h₃
      (B := 3 * Q ^ 4 * f z) (fun y hy ↦ (hr₄ y hy).trans (by
        have h := mul_le_mul_of_nonneg_left (hmass y hy) (by positivity : 0 ≤ Q ^ 4)
        linarith only [h]))
    constructor
    · linarith only [hfirst]
    · have h : 0 ≤ Q ^ 4 * f z * z ^ 3 := by positivity
      nlinarith only [hsecond, h]
  · have hgain : 1 ≤ Q * z := le_of_not_ge hsmall
    have hgain_sq : 1 ≤ (Q * z) ^ 2 := by nlinarith only [hgain, sq_nonneg (Q * z - 1)]
    have hlin := mul_le_mul_of_nonneg_right hgain (by positivity : 0 ≤ Q * f z)
    have hquad := mul_le_mul_of_nonneg_right hgain_sq (by positivity : 0 ≤ z * Q ^ 2 * f z)
    have hsecond : |z * f₂ z - f₁ z| ≤ z * (Q ^ 2 * f z) + Q * f z := calc
      _ ≤ |z * f₂ z| + |f₁ z| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul, abs_of_pos hz]
        exact add_le_add (mul_le_mul_of_nonneg_left (hr₂ z hzz) hz.le) (hr₁ z hzz)
    constructor
    · have h := hr₁ z hzz
      have hnonneg : 0 ≤ Q ^ 2 * f z * z := by positivity
      nlinarith only [h, hlin, hnonneg]
    · nlinarith only [hsecond, hlin, hquad]

/-- A nonzero secant coefficient in the square-root parameter excludes a
one-sided Lipschitz bound in the squared parameter. -/
theorem not_eventually_abs_sub_le_of_sqrt_secant {f : ℝ → ℝ} {a L C : ℝ}
    (hL : L ≠ 0)
    (h : Tendsto (fun z : ℝ ↦ (f (z ^ 2) - a) / z) (𝓝[>] 0) (𝓝 L)) :
    ¬ (∀ᶠ u in 𝓝[>] (0 : ℝ), |f u - a| ≤ C * u) := by
  intro hb
  have hsq : Tendsto (fun z : ℝ ↦ z ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with z hz
      exact pow_pos (show 0 < z from hz) 2
  have hc : Tendsto (fun z : ℝ ↦ C * z) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun z : ℝ ↦ C * z) := continuous_const.mul continuous_id
    simpa only [mul_zero] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hbound : ∀ᶠ z in 𝓝[>] (0 : ℝ), |(f (z ^ 2) - a) / z| ≤ C * z := by
    filter_upwards [hsq.eventually hb, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with z hz hp
    change 0 < z at hp
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_assoc, ← pow_two]
    exact hz
  have habs : Tendsto (fun z : ℝ ↦ |(f (z ^ 2) - a) / z|) (𝓝[>] 0) (𝓝 |L|) :=
    continuous_abs.continuousAt.tendsto.comp h
  exact (not_le_of_gt (abs_pos.mpr hL)) (le_of_tendsto_of_tendsto habs hc hbound)

/-- A differentiable interior response with a nonzero square-root coefficient
has derivatives of arbitrarily large magnitude in every right neighborhood. -/
theorem exists_abs_deriv_gt_of_sqrt_secant {f : ℝ → ℝ} {r L : ℝ}
    (hr : 0 < r) (hL : L ≠ 0) (hf : ContinuousOn f (Icc 0 r))
    (hd : DifferentiableOn ℝ f (Ioo 0 r))
    (h : Tendsto (fun z : ℝ ↦ (f (z ^ 2) - f 0) / z) (𝓝[>] 0) (𝓝 L))
    (C : ℝ) : ∃ u ∈ Ioo 0 r, C < |deriv f u| := by
  by_contra hno
  apply not_eventually_abs_sub_le_of_sqrt_secant (C := C) hL h
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    nhdsWithin_le_nhds (Iio_mem_nhds hr)] with u hpos hu
  change 0 < u at hpos
  change u < r at hu
  have hcont : ContinuousOn f (Icc 0 u) := hf.mono fun _ hy ↦ ⟨hy.1, hy.2.trans hu.le⟩
  have hdiff : DifferentiableOn ℝ f (Ioo 0 u) := hd.mono fun _ hy ↦ ⟨hy.1, hy.2.trans hu⟩
  obtain ⟨x, hx, hs⟩ := exists_deriv_eq_slope f hpos hcont hdiff
  have hbound : |deriv f x| ≤ C := le_of_not_gt fun hgt ↦ hno ⟨x, ⟨hx.1, hx.2.trans hu⟩, hgt⟩
  rwa [hs, sub_zero, abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at hbound

end Mettapedia.Analysis.EvenSquareResponse
