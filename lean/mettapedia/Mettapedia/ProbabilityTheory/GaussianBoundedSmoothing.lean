/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Complex.Liouville

/-!
# Gaussian smoothing of bounded measurable functions

Convolution with a real Gaussian of variance c>0 has an entire extension.
For a bounded measurable complex function with norm at most B, its extension
has norm at most B*exp((Im z)^2/(2*c)). Cauchy's estimate therefore bounds
its derivative of every order n at every real center by
n!*B*exp(1/2)/(sqrt c)^n. No derivatives of the original function are assumed.
The real restriction is proved equal to the actual translated Gaussian
integral, with its normalization retained.

A separate obstruction shows why a small centered Gaussian L1 norm cannot
replace the boundedness hypothesis with a small constant: bounded tail
indicators have integrals tending to zero, while their Gaussian convolutions
at translating centers tend to one. This concerns uniformity in the mean,
not a failure of a weighted or restricted-boundary estimate.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
namespace Mettapedia.ProbabilityTheory.GaussianBoundedSmoothing

/-- Gaussian integral with a complex exponential source. -/
def laplace (f : ℝ → ℂ) (c : ℝ≥0) (z : ℂ) : ℂ :=
  ∫ t, f t * Complex.exp (z * t) ∂gaussianReal 0 c

/-- Entire Gaussian convolution written using the centered reference law. -/
def smooth (f : ℝ → ℂ) (c : ℝ≥0) (z : ℂ) : ℂ :=
  Complex.exp (-z^2 / (2*c)) * laplace f c (z/c)

lemma integrable_laplace (f : ℝ → ℂ) (hf : Measurable f) (c : ℝ≥0)
    {B : ℝ} (hB : ∀t, ‖f t‖ ≤ B) (z : ℂ) :
    Integrable (fun t => f t * Complex.exp (z*t)) (gaussianReal 0 c) := by
  have hz : z.re ∈ interior (integrableExpSet id (gaussianReal 0 c)) := by simp
  have hi := integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet hz 0
  simp only [pow_zero, one_mul, id_eq] at hi
  exact hi.bdd_mul hf.aestronglyMeasurable (ae_of_all _ hB)

lemma laplace_deriv (f : ℝ → ℂ) (hf : Measurable f) (c : ℝ≥0)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀t, ‖f t‖ ≤ B) (z : ℂ) :
    HasDerivAt (laplace f c)
      (∫ t, f t * ((t:ℂ) * Complex.exp (z*t)) ∂gaussianReal 0 c) z := by
  have hi := integrable_pow_abs_mul_exp_add_of_integrable_exp_mul
    (X:=id) (μ:=gaussianReal 0 c) (v:=z.re) (t:=2) (x:=1)
    (integrable_exp_mul_gaussianReal (z.re+2))
    (integrable_exp_mul_gaussianReal (z.re-2)) (by norm_num) (by norm_num) 1
  simp only [pow_one, id_eq, one_mul] at hi
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun z t => f t * Complex.exp (z*t))
    (F':=fun z t => f t * ((t:ℂ) * Complex.exp (z*t)))
    (bound:=fun t => B * (|t| * Real.exp (z.re*t+|t|)))
    (Metric.ball_mem_nhds z (by norm_num : (0:ℝ)<1))
    ?_ (integrable_laplace f hf c hB z) ?_ ?_ (hi.const_mul B) ?_).2
  · exact .of_forall (fun _ => by fun_prop)
  · fun_prop
  · refine ae_of_all _ (fun t w hw => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    apply mul_le_mul (hB t) _ (by positivity) hB0
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply Real.exp_le_exp.mpr
    have hdist : ‖w-z‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
    have ha := (Complex.abs_re_le_norm (w-z)).trans hdist.le
    have hb : |(w.re-z.re)*t| ≤ |t| := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right ha (abs_nonneg t)).trans_eq (one_mul _)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    nlinarith [le_abs_self ((w.re-z.re)*t)]
  · refine ae_of_all _ (fun t w _ => ?_)
    simpa [mul_comm] using ((hasDerivAt_id w).mul_const (t:ℂ)).cexp.const_mul (f t)

lemma laplace_bound (f : ℝ → ℂ) (hf : Measurable f) (c : ℝ≥0)
    {B : ℝ} (hB : ∀t, ‖f t‖ ≤ B) (z : ℂ) :
    ‖laplace f c z‖ ≤ B * Real.exp (c*z.re^2/2) := by
  calc
    ‖laplace f c z‖ ≤ ∫ t, ‖f t * Complex.exp (z*t)‖ ∂gaussianReal 0 c :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t, B * Real.exp (z.re*t) ∂gaussianReal 0 c := by
      apply integral_mono (integrable_laplace f hf c hB z).norm
        ((integrable_exp_mul_gaussianReal z.re).const_mul B)
      intro t
      simpa [norm_mul, Complex.norm_exp] using
        mul_le_mul_of_nonneg_right (hB t) (Real.exp_pos (z.re*t)).le
    _ = B * Real.exp (c*z.re^2/2) := by
      rw [integral_const_mul]
      congr 1
      simpa only [mgf, id_eq, zero_mul, zero_add] using
        congrFun (mgf_id_gaussianReal (μ:=0) (v:=c)) z.re

lemma smooth_differentiable (f : ℝ → ℂ) (hf : Measurable f) (c : ℝ≥0)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀t, ‖f t‖ ≤ B) :
    Differentiable ℂ (smooth f c) := by
  have hl : Differentiable ℂ (laplace f c) := fun z =>
    (laplace_deriv f hf c hB0 hB z).differentiableAt
  unfold smooth
  fun_prop

lemma smooth_bound (f : ℝ → ℂ) (hf : Measurable f) (c : ℝ≥0) (hc : c ≠ 0)
    {B : ℝ} (hB : ∀t, ‖f t‖ ≤ B) (z : ℂ) :
    ‖smooth f c z‖ ≤ B * Real.exp (z.im^2/(2*c)) := by
  have hcR : (c:ℝ) ≠ 0 := by exact_mod_cast hc
  unfold smooth
  rw [norm_mul, Complex.norm_exp]
  calc
    Real.exp (-z^2/(2*(c:ℂ))).re * ‖laplace f c (z/c)‖ ≤
      Real.exp (-z^2/(2*(c:ℂ))).re * (B*Real.exp (c*(z/c).re^2/2)) :=
      mul_le_mul_of_nonneg_left (laplace_bound f hf c hB (z/c)) (Real.exp_pos _).le
    _ = B*Real.exp (z.im^2/(2*c)) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      simp [Complex.div_re, pow_two, Complex.normSq_apply]
      field_simp [hcR]
      ring

lemma smooth_cauchy (f : ℝ → ℂ) (hf : Measurable f) (c : ℝ≥0) (hc : c ≠ 0)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀t, ‖f t‖ ≤ B) (x : ℝ)
    (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ‖iteratedDeriv n (smooth f c) (x:ℂ)‖ ≤
      n.factorial * (B * Real.exp (r^2/(2*c))) / r^n := by
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    (smooth_differentiable f hf c hB0 hB).diffContOnCl
  intro z hz
  apply (smooth_bound f hf c hc hB z).trans
  apply mul_le_mul_of_nonneg_left _ hB0
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hz' : ‖z-(x:ℂ)‖ = r := mem_sphere_iff_norm.mp hz
  have h := Complex.abs_im_le_norm (z-(x:ℂ))
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, hz'] at h
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg z.im) hr.le).2 h

/-- All derivative orders are paid by the Gaussian, without regularity of `f`. -/
theorem smooth_cauchy_sqrt (f : ℝ → ℂ) (hf : Measurable f) (c : ℝ≥0) (hc : c ≠ 0)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀t, ‖f t‖ ≤ B) (x : ℝ) (n : ℕ) :
    ‖iteratedDeriv n (smooth f c) (x:ℂ)‖ ≤
      n.factorial * (B * Real.exp (1/2)) / (Real.sqrt c)^n := by
  have hc0 : (0:ℝ)<c := by exact_mod_cast (pos_iff_ne_zero.mpr hc)
  have h := smooth_cauchy f hf c hc hB0 hB x n (Real.sqrt_pos.mpr hc0)
  rw [Real.sq_sqrt hc0.le] at h
  have he : (c:ℝ)/(2*c)=1/2 := by field_simp
  rwa [he] at h

lemma pdf_shift (c : ℝ≥0) (hc : c ≠ 0) (x t : ℝ) :
    gaussianPDFReal x c t = gaussianPDFReal 0 c t *
      Real.exp (-x^2/(2*c)+x*t/c) := by
  have hcR : (c:ℝ)≠0 := by exact_mod_cast hc
  simp only [gaussianPDFReal_def, sub_zero, mul_assoc, ← Real.exp_add]
  congr 2
  field_simp [hcR]
  ring

lemma smooth_real (f : ℝ → ℂ) (c : ℝ≥0) (hc : c ≠ 0) (x : ℝ) :
    smooth f c (x:ℂ) = ∫ t, f t ∂gaussianReal x c := by
  unfold smooth laplace
  rw [← integral_const_mul]
  rw [integral_gaussianReal_eq_integral_smul hc,
    integral_gaussianReal_eq_integral_smul hc]
  apply integral_congr_ae
  refine ae_of_all _ (fun t => ?_)
  dsimp only
  rw [pdf_shift c hc x t]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_exp,
    Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  rw [Complex.exp_add]
  have he : (x:ℂ)/(c:ℂ)*(t:ℂ)=(x:ℂ)*(t:ℂ)/(c:ℂ) := by ring
  rw [he]
  ring

/-- The extension agrees with convolution on the real axis. -/
theorem smooth_real_translate (f : ℝ → ℂ) (hf : Measurable f)
    (c : ℝ≥0) (hc : c ≠ 0) (x : ℝ) :
    smooth f c (x:ℂ) = ∫ t, f (t+x) ∂gaussianReal 0 c := by
  rw [smooth_real f c hc x]
  have hm := gaussianReal_map_add_const (μ:=0) (v:=c) x
  simp only [zero_add] at hm
  rw [← hm, integral_map (by fun_prop) hf.aestronglyMeasurable]

/-- A bounded family escaping to infinity. -/
def tailMark (n : ℕ) (t : ℝ) : ℂ := if (n:ℝ)<t then 1 else 0

lemma tailMark_measurable (n : ℕ) : Measurable (tailMark n) := by
  unfold tailMark
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_const measurable_const

lemma tailMark_bound (n : ℕ) (t : ℝ) : ‖tailMark n t‖ ≤ 1 := by
  unfold tailMark
  split <;> simp

lemma tail_integral_norm_tendsto (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun n => ∫t, ‖tailMark n t‖ ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence
    (μ:=μ) (F:=fun n t => ‖tailMark n t‖) (f:=fun _ => (0:ℝ))
    (fun _ => (1:ℝ)) (fun n => (tailMark_measurable n).norm.aestronglyMeasurable)
    (integrable_const 1) (fun n => ae_of_all _ (fun t => by simpa using tailMark_bound n t))
    (ae_of_all _ (fun t => ?_))
  · simpa using h
  obtain ⟨N,hN⟩ := exists_nat_gt t
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnR : (N:ℝ)≤n := by exact_mod_cast hn
  simp [tailMark, not_lt.mpr (by linarith : t≤(n:ℝ))]

lemma shifted_tail_integral_tendsto (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun n => ∫t, tailMark n (t+2*(n:ℝ)) ∂μ) atTop (𝓝 (1:ℂ)) := by
  have h := tendsto_integral_of_dominated_convergence
    (μ:=μ) (F:=fun n t => tailMark n (t+2*(n:ℝ))) (f:=fun _ => (1:ℂ))
    (fun _ => (1:ℝ)) (fun n => ((tailMark_measurable n).comp (by fun_prop)).aestronglyMeasurable)
    (integrable_const 1) (fun n => ae_of_all _ (fun t => tailMark_bound n _))
    (ae_of_all _ (fun t => ?_))
  · simpa using h
  obtain ⟨N,hN⟩ := exists_nat_gt (-t)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnR : (N:ℝ)≤n := by exact_mod_cast hn
  simp [tailMark, show (n:ℝ)<t+2*(n:ℝ) by linarith]

lemma smooth_tail_tendsto (c : ℝ≥0) (hc : c ≠ 0) :
    Tendsto (fun n => smooth (tailMark n) c (2*(n:ℝ):ℝ)) atTop (𝓝 (1:ℂ)) := by
  convert shifted_tail_integral_tendsto (gaussianReal 0 c) using 1
  funext n
  exact smooth_real_translate _ (tailMark_measurable n) c hc _

/-- Centered Gaussian L1 smallness does not control all translated means. -/
theorem exists_small_L1_large_translate (c : ℝ≥0) (hc : c ≠ 0)
    {epsilon r : ℝ} (he : 0 < epsilon) (hr : r < 1) :
    ∃ n : ℕ, (∫ t, ‖tailMark n t‖ ∂gaussianReal 0 c) < epsilon ∧
      r < (smooth (tailMark n) c (2*(n:ℝ):ℝ)).re := by
  have h1 := (tail_integral_norm_tendsto (gaussianReal 0 c)).eventually (gt_mem_nhds he)
  have ht := (Complex.continuous_re.tendsto (1:ℂ)).comp (smooth_tail_tendsto c hc)
  have h2 := ht.eventually (lt_mem_nhds hr)
  exact (h1.and h2).exists

end Mettapedia.ProbabilityTheory.GaussianBoundedSmoothing
