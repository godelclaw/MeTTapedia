import Mettapedia.ProbabilityTheory.ExcessMoments

/-!
# From a quadratic error to a joint exponential moment

At small amplitudes a quadratic error divided by the input scale
can be absorbed using the output amplitude. At larger amplitudes
a simultaneous estimate above a threshold suffices. The resulting
cost is uniform even if the price in the large-amplitude estimate
grows with the scale.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory Real

namespace Mettapedia.ProbabilityTheory.QuadraticBootstrap

variable {L r δ C ε a p : ℝ}

/-- The regular estimate is needed only below the separating threshold. -/
theorem split (hL : 0 ≤ L) (hr : 0 < r)
    (hδ : 6*L*δ^2 ≤ 1/4) (hC : 0 ≤ C) (hε : L*C*ε ≤ 1/16)
    (ha : 6*L*r^2 ≤ a) (hp : 2*p ≤ a*ε^2) (he : 0 ≤ ε)
    {u x z : ℝ} (hu : 0 ≤ u)
    (h : u ≤ ε → r*u ≤ δ*(2+x+z) + C/r*x^2) :
    L*(r*u)^2 ≤ 12*L*δ^2 + (x^2 + z^2 + max (a*u^2 - p) 0)/3 := by
  by_cases hs : u ≤ ε
  · have hb := mul_le_mul_of_nonneg_left (h hs) (mul_nonneg hr.le hu)
    have h1 : (r*u)^2 ≤ δ^2*(2+x+z)^2 + 2*C*u*x^2 := by
      have hh : r*u*(C/r*x^2) = C*u*x^2 := by field_simp
      rw [mul_add, hh] at hb
      nlinarith only [hb, sq_nonneg (r*u-δ*(2+x+z))]
    have h2 : (2+x+z)^2 ≤ 3*(4+x^2+z^2) := by
      nlinarith only [sq_nonneg (2-x),sq_nonneg (2-z),sq_nonneg (x-z)]
    have hc := (mul_le_mul_of_nonneg_left hs (mul_nonneg hL hC)).trans hε
    linarith only [mul_le_mul_of_nonneg_left h1 hL,
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hL (sq_nonneg δ)),
      mul_le_mul_of_nonneg_right hc (sq_nonneg x),
      mul_le_mul_of_nonneg_right hδ (sq_nonneg x),
      mul_le_mul_of_nonneg_right hδ (sq_nonneg z),
      le_max_right (a*u^2-p) 0, sq_nonneg x, sq_nonneg z]
  · have hn := (show 0 ≤ 6*L*r^2 by positivity).trans ha
    have hu' := pow_le_pow_left₀ he (not_le.mp hs).le 2
    linarith only [mul_le_mul_of_nonneg_left hu' hn,
      mul_le_mul_of_nonneg_right ha (sq_nonneg u), hp, le_max_left (a*u^2-p) 0,
      mul_nonneg hL (sq_nonneg δ), sq_nonneg x, sq_nonneg z]

private lemma three_exp (x y z : ℝ) :
    exp ((x+y+z)/3) ≤ (exp x + exp y + exp z)/3 := by
  have h := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have g := convexOn_exp.2 (Set.mem_univ ((1/2:ℝ)*x+1/2*y)) (Set.mem_univ z)
    (show (0:ℝ) ≤ 2/3 by norm_num) (show (0:ℝ) ≤ 1/3 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h g
  rw [show (x+y+z)/3 = 2/3*(1/2*x+1/2*y)+1/3*z by ring]
  linarith only [h,g]

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Simultaneous bootstrap for one test class. The large-output bound
includes its full extensive price. Selection of the large outputs
inside this proof costs at most two per test. -/
theorem moment (s : Finset ι) (u x z : ι → Ω → ℝ)
    (hL : 0 ≤ L) (hr : 0 < r)
    (hδ : 6*L*δ^2 ≤ 1/4) (hC : 0 ≤ C) (hε : L*C*ε ≤ 1/16)
    (ha : 6*L*r^2 ≤ a) (hp : 2*p ≤ a*ε^2) (he : 0 ≤ ε)
    (hu : ∀ i ∈ s, Measurable (u i)) (hn : ∀ i ∈ s, ∀ w, 0 ≤ u i w)
    (h : ∀ᵐ w ∂μ, ∀ i ∈ s, u i w ≤ ε →
      r*u i w ≤ δ*(2+x i w+z i w) + C/r*(x i w)^2)
    (hx : Integrable (fun w => exp (∑ i ∈ s, (x i w)^2)) μ)
    (hz : Integrable (fun w => exp (∑ i ∈ s, (z i w)^2)) μ)
    (hi : ∀ t ⊆ s, Integrable (fun w => exp (∑ i ∈ t, a*(u i w)^2)) μ)
    (hb : ∀ t ⊆ s, (∫ w, exp (∑ i ∈ t, a*(u i w)^2) ∂μ) ≤ exp (p*t.card)) :
    Integrable (fun w => exp (∑ i ∈ s, L*(r*u i w)^2)) μ ∧
    (∫ w, exp (∑ i ∈ s, L*(r*u i w)^2) ∂μ) ≤ exp (12*L*δ^2*s.card) *
      (((∫ w, exp (∑ i ∈ s, (x i w)^2) ∂μ) +
        (∫ w, exp (∑ i ∈ s, (z i w)^2) ∂μ) + 2^s.card)/3) := by
  let A (w : Ω) := ∑ i ∈ s, (x i w)^2
  let B (w : Ω) := ∑ i ∈ s, (z i w)^2
  let H (w : Ω) := ∑ i ∈ s, max (a*(u i w)^2 - p) 0
  obtain ⟨hI,hH⟩ : Integrable (fun w => exp (H w)) μ ∧
      (∫ w, exp (H w) ∂μ) ≤ 2^s.card := by
    refine FiniteExponentialSources.excess_moment s (fun i w => a*(u i w)^2)
      (fun _ => p) (fun i hi' => ((hu i hi').pow_const 2).const_mul _) hi ?_
    intro t ht
    simpa only [sum_const, nsmul_eq_mul, mul_comm p] using hb t ht
  let b := exp (12*L*δ^2*s.card)
  have he' : ∀ᵐ w ∂μ, exp (∑ i ∈ s, L*(r*u i w)^2) ≤
      b * ((exp (A w)+exp (B w)+exp (H w))/3) := by
    filter_upwards [h] with w hw
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (three_exp _ _ _) (exp_nonneg _))
    unfold b
    rw [← exp_add]
    apply exp_le_exp.mpr
    have hh := sum_le_sum (s := s) fun i hi' =>
      split hL hr hδ hC hε ha hp he (hn i hi' w) (hw i hi')
    simp only [sum_add_distrib, ← Finset.sum_div, sum_const, nsmul_eq_mul] at hh
    unfold A B H
    linarith only [hh]
  have hg : Integrable (fun w => b * ((exp (A w)+exp (B w)+exp (H w))/3)) μ :=
    (((hx.add hz).add hI).div_const _).const_mul _
  have hm : Measurable (fun w => exp (∑ i ∈ s, L*(r*u i w)^2)) :=
    (Finset.measurable_sum _ fun i hi' =>
      (((hu i hi').const_mul r).pow_const 2).const_mul L).exp
  have h0 := hg.mono' hm.aestronglyMeasurable (by
    filter_upwards [he'] with w hw
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact hw)
  refine ⟨h0,(integral_mono_ae h0 hg he').trans ?_⟩
  have hsum : Integrable (fun w => exp (A w)+exp (B w)) μ := hx.add hz
  have ha' : Integrable (fun w => exp (A w)) μ := hx
  have hb' : Integrable (fun w => exp (B w)) μ := hz
  rw [integral_const_mul, integral_div, integral_add hsum hI, integral_add ha' hb']
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add_right hH _) (by norm_num)) (exp_nonneg _)

end Mettapedia.ProbabilityTheory.QuadraticBootstrap
