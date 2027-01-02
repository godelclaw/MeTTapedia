import Mettapedia.ProbabilityTheory.GaussianChannel
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Entropy comparison for noisy unit vectors

A sign at a random probe gives an experiment with a uniformly bounded
likelihood. For weak Gaussian signals it dominates the Gaussian observation
in relative entropy, uniformly over both input distributions on the unit
sphere. The probe law and comparison coefficient are independent of these
distributions. This allows conditional input laws.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped RealInnerProductSpace

namespace Mettapedia.ProbabilityTheory.GaussianChannel

/-- Relative entropy integrand for densities against a common reference. -/
def entropy (p q : ℝ) := q * klFun (p / q)

private lemma entropy_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ entropy p q := mul_nonneg hq (klFun_nonneg (div_nonneg hp hq))

private lemma entropy_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    entropy p q ≤ (p-q)^2 / q := by
  unfold entropy klFun
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hp hq)) hp.le
  field_simp
  have hh := mul_le_mul_of_nonneg_right h hq.le
  field_simp at hh
  nlinarith only [mul_le_mul_of_nonneg_left hh hp.le]

private lemma entropy_ge {p q m : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpm : p ≤ m) (hqm : q ≤ m) :
    (p-q)^2 ≤ 4*m*entropy p q := by
  have hu : 0 < √p := sqrt_pos.2 hp
  have hv : 0 < √q := sqrt_pos.2 hq
  have h := log_le_sub_one_of_pos (div_pos hv hu)
  rw [log_div hv.ne' hu.ne', log_sqrt hp.le, log_sqrt hq.le] at h
  have h₁ : (√p-√q)^2 ≤ entropy p q := by
    unfold entropy klFun
    rw [log_div hp.ne' hq.ne', mul_sub, mul_add, ← mul_assoc, mul_div_cancel₀ _ hq.ne',
      mul_one]
    have hh := mul_le_mul_of_nonneg_left h hp.le
    rw [mul_sub, mul_sub, show p * (√q / √p) = √p * √q by
      field_simp
      rw [sq_sqrt hp.le]] at hh
    nlinarith only [hh, sq_sqrt hp.le, sq_sqrt hq.le]
  have h₂ : (√p + √q)^2 ≤ 4*m := by
    nlinarith only [hpm,hqm,sq_sqrt hp.le,sq_sqrt hq.le,sq_nonneg (√p-√q)]
  calc
    (p-q)^2 = (√p+√q)^2 * (√p-√q)^2 := by
      rw [← mul_pow, ← sq_sub_sq, sq_sqrt hp.le, sq_sqrt hq.le]
    _ ≤ _ := mul_le_mul h₂ h₁ (sq_nonneg _) (by linarith)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Tilt of the probe relative to a standard Gaussian before normalization. -/
def weight (y : E) := (1+‖y‖)^2 * exp ‖y‖

/-- Bounded contrast of a unit vector at a fixed probe. -/
def probe (s : ℝ) (y x : E) :=
  (exp (s * ⟪x,y⟫) - 1) / (s * (1+‖y‖) * exp (2*s*‖y‖))

omit [InnerProductSpace ℝ E] in
lemma weight_one (y : E) : 1 ≤ weight y := by
  have h := one_le_exp (norm_nonneg y)
  unfold weight
  nlinarith [mul_nonneg (show 0 ≤ (1+‖y‖)^2 - 1 by nlinarith [norm_nonneg y])
    (exp_pos ‖y‖).le]

lemma probe_le {s : ℝ} (hs : 0 < s) {x : E} (hx : ‖x‖ = 1) (y : E) :
    |probe s y x| ≤ 1 := by
  have hi := abs_real_inner_le_norm x y
  rw [hx, one_mul] at hi
  have hz : 0 ≤ s * ‖y‖ := by positivity
  have h₁ : s * ⟪x,y⟫ ≤ s * ‖y‖ := by gcongr; exact (abs_le.mp hi).2
  have h₂ : -(s*‖y‖) ≤ s * ⟪x,y⟫ := by
    nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mp hi).1 hs.le]
  have h₃ : exp (s * ⟪x,y⟫) - 1 ≤ s * ‖y‖ * exp (s*‖y‖) := by
    have h₄ := mul_le_mul_of_nonneg_right (add_one_le_exp (-(s*‖y‖))) (exp_pos (s*‖y‖)).le
    rw [← exp_add, neg_add_cancel, exp_zero] at h₄
    linarith only [h₄, exp_le_exp.mpr h₁]
  unfold probe
  rw [abs_div, abs_of_pos (show 0 < s*(1+‖y‖)*exp (2*s*‖y‖) by positivity),
    div_le_iff₀ (by positivity), one_mul]
  have hb : s * ‖y‖ * exp (s*‖y‖) ≤ s*(1+‖y‖)*exp (2*s*‖y‖) := by
    gcongr <;> nlinarith
  apply le_trans _ hb
  exact abs_le.mpr ⟨by linarith only [add_one_le_exp (s * ⟪x,y⟫), h₂,
    mul_le_mul_of_nonneg_left (one_le_exp hz) hz], h₃⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma weight_mem (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Integrable weight (stdGaussian E) := by
  obtain ⟨c,hc,hi⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian E)
  refine (hi.const_mul (exp (9/(4*c)))).mono' (by unfold weight; fun_prop) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le zero_lt_one (weight_one y))]
  calc
    weight y ≤ (exp ‖y‖)^2 * exp ‖y‖ := by
      unfold weight
      gcongr
      linarith [add_one_le_exp ‖y‖]
    _ ≤ _ := by
      rw [sq, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
      field_simp
      nlinarith [sq_nonneg (2*c*‖y‖-3)]

variable {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s η : ℝ}

/-- The contrast averaged over an input law. -/
def contrast (s : ℝ) (μ : Measure E) (y : E) := ∫ x, probe s y x ∂μ

omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma contrast_le (hs : 0 < s) (hμ : ∀ᵐ x ∂μ, ‖x‖ = 1) (y : E) :
    |contrast s μ y| ≤ 1 := by
  have h : ∀ᵐ x ∂μ, ‖probe s y x‖ ≤ 1 := by
    filter_upwards [hμ] with x hx
    rw [Real.norm_eq_abs]
    exact probe_le hs hx y
  simpa [Real.norm_eq_abs, contrast] using norm_integral_le_of_norm_le_const h

omit [IsProbabilityMeasure μ] in
lemma measurable_contrast [SFinite μ] (s : ℝ) : Measurable (contrast s μ) := by
  have hm : StronglyMeasurable (fun z : E × E => probe s z.1 z.2) := by
    unfold probe
    exact Measurable.stronglyMeasurable (by fun_prop)
  exact (hm.integral_prod_right' (ν := μ)).measurable

private lemma observation_eq (hs : 0 < s) (hμ : ∀ᵐ x ∂μ, ‖x‖ = 1) (y : E) :
    output (scaled (s^2) μ) y =
      exp (-(s^2/2)) * (1 + s * (1+‖y‖) * exp (2*s*‖y‖) * contrast s μ y) := by
  have hi : Integrable (probe s y) μ := by
    refine Integrable.of_bound (by unfold probe; fun_prop) 1 ?_
    filter_upwards [hμ] with x hx
    rw [Real.norm_eq_abs]
    exact probe_le hs hx y
  unfold output scaled contrast
  rw [integral_map (by fun_prop) (by unfold shift; fun_prop), sqrt_sq hs.le,
    ← integral_const_mul, show (1:ℝ) = ∫ _x, (1:ℝ) ∂μ by simp,
    ← integral_add (integrable_const _) (hi.const_mul _), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hμ] with x hx
  simp only [shift, norm_smul, Real.norm_eq_abs, abs_of_pos hs, hx, mul_one, real_inner_smul_left,
    integral_const, probReal_univ, one_smul]
  rw [sub_eq_neg_add, exp_add]
  unfold probe
  rw [mul_div_cancel₀ _ (by positivity)]
  ring

private lemma observation_ge (hs : 0 < s) (hμ : ∀ᵐ x ∂μ, ‖x‖ = 1) (y : E) :
    exp (-(s^2/2)) * exp (-(s*‖y‖)) ≤ output (scaled (s^2) μ) y := by
  have hi : Integrable (fun x => exp (s * ⟪x,y⟫)) μ := by
    refine Integrable.of_bound (by fun_prop) (exp (s * ‖y‖)) ?_
    filter_upwards [hμ] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
    gcongr
    simpa [hx] using real_inner_le_norm x y
  unfold output scaled
  rw [integral_map (by fun_prop) (by unfold shift; fun_prop), sqrt_sq hs.le]
  calc
    _ = ∫ _x, exp (-(s^2/2)) * exp (-(s*‖y‖)) ∂μ := by simp
    _ ≤ ∫ x, exp (-(s^2/2)) * exp (s * ⟪x,y⟫) ∂μ := by
      apply integral_mono_ae (integrable_const _) (hi.const_mul _)
      filter_upwards [hμ] with x hx
      have hh := abs_real_inner_le_norm x y
      rw [hx, one_mul] at hh
      gcongr
      nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mp hh).1 hs.le]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hμ] with x hx
      simp only [shift, real_inner_smul_left, norm_smul, hx, Real.norm_eq_abs, abs_of_pos hs,
        mul_one, sub_eq_neg_add, exp_add]

/-- Entropy between signs conditional on the same probe. The arguments
are the two signed biases, with absolute value strictly below one. -/
def signEntropy (p q : ℝ) :=
  (entropy (1+p) (1+q) + entropy (1-p) (1-q)) / 2

private lemma sign_bounds {p q : ℝ} (hη : η < 1) (hp : |p| ≤ η) (hq : |q| ≤ η) :
    0 ≤ signEntropy p q ∧ (p-q)^2 ≤ 4*(1+η)*signEntropy p q ∧
    signEntropy p q ≤ (2*η)^2/(1-η) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hp
  obtain ⟨hl',hu'⟩ := abs_le.mp hq
  have h {a b : ℝ} (ha : |a| ≤ η) (hb : |b| ≤ η) :
      0 ≤ entropy (1+a) (1+b) ∧ (a-b)^2 ≤ 4*(1+η)*entropy (1+a) (1+b) ∧
      entropy (1+a) (1+b) ≤ (2*η)^2 / (1-η) := by
    obtain ⟨ha',ha''⟩ := abs_le.mp ha
    obtain ⟨hb',hb''⟩ := abs_le.mp hb
    have hu : 0 < 1+a := by linarith
    have hv : 0 < 1+b := by linarith
    refine ⟨entropy_nonneg hu.le hv.le, ?_, (entropy_le hu hv).trans ?_⟩
    · simpa only [add_sub_add_left_eq_sub] using
        entropy_ge (m := 1+η) hu hv (by linarith) (by linarith)
    refine (div_le_div_of_nonneg_left (sq_nonneg _) (show 0 < 1-η by linarith) (by linarith)).trans ?_
    apply div_le_div_of_nonneg_right _ (by linarith)
    rw [← sq_abs]
    gcongr
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h₁ := h hp hq
  have h₂ := h (a := -p) (b := -q) (by simpa) (by simpa)
  simp only [← sub_eq_add_neg, neg_sub_neg, sub_sq_comm q p] at h₂
  unfold signEntropy
  exact ⟨by linarith [h₁.1,h₂.1], by linarith [h₁.2.1,h₂.2.1], by linarith [h₁.2.2,h₂.2.2]⟩

private lemma pointwise (hs : 0 < s) (hu : 5*s ≤ 1) (hη : 0 < η) (hη' : η < 1)
    (hμ : ∀ᵐ x ∂μ, ‖x‖ = 1) (hν : ∀ᵐ x ∂ν, ‖x‖ = 1) (y : E) :
    entropy (output (scaled (s^2) μ) y) (output (scaled (s^2) ν) y) ≤
      (4*(1+η)*s^2/η^2) *
      (weight y * signEntropy (η * contrast s μ y) (η * contrast s ν y)) := by
  have h₁ := observation_ge hs hμ y
  have h₂ := observation_ge hs hν y
  have h₃ : 0 < exp (-(s^2/2)) * exp (-(s*‖y‖)) := by positivity
  have hi {x : ℝ} (hx : |x| ≤ 1) : |η*x| ≤ η := by
    rw [abs_mul, abs_of_pos hη]
    simpa using mul_le_mul_of_nonneg_left hx hη.le
  have hsig := sign_bounds hη' (hi (contrast_le hs hμ y)) (hi (contrast_le hs hν y))
  have he : exp (-(s^2/2)) * (exp (2*s*‖y‖))^2 ≤ exp ‖y‖ * exp (-(s*‖y‖)) := by
    rw [sq (exp _), ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
    nlinarith only [sq_nonneg s, mul_le_mul_of_nonneg_right hu (norm_nonneg y)]
  refine (entropy_le (h₃.trans_le h₁) (h₃.trans_le h₂)).trans ?_
  refine (div_le_div_of_nonneg_left (sq_nonneg _) h₃ h₂).trans ?_
  rw [observation_eq hs hμ y, observation_eq hs hν y]
  calc
    _ = s^2 * (1+‖y‖)^2 * (contrast s μ y - contrast s ν y)^2 *
        ((exp (-(s^2/2)) * (exp (2*s*‖y‖))^2) / exp (-(s*‖y‖))) := by
          field_simp
          ring
    _ ≤ s^2 * (1+‖y‖)^2 * (contrast s μ y - contrast s ν y)^2 * exp ‖y‖ :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr he) (by positivity)
    _ = (s^2 / η^2) * weight y * (η * contrast s μ y - η * contrast s ν y)^2 := by
      unfold weight
      field_simp
    _ ≤ _ := by
      have hw : 0 ≤ weight y := zero_le_one.trans (weight_one y)
      have := mul_le_mul_of_nonneg_left hsig.2.1 (show 0 ≤ s^2 / η^2 * weight y by positivity)
      exact this.trans_eq (by ring)

/-- Normalizing mass of the random probe. -/
def probeMass (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :=
  ∫ y, weight y ∂stdGaussian E

lemma probeMass_one (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    1 ≤ probeMass E := by
  simpa [probeMass] using integral_mono (integrable_const 1) (weight_mem E) weight_one

/-- Relative entropy of the joint observation of the probe and sign.
The tilt of the probe is common to the two laws. -/
def boundedCost (s η : ℝ) (μ ν : Measure E) :=
  (∫ y, weight y * signEntropy (η * contrast s μ y) (η * contrast s ν y)
    ∂stdGaussian E) / probeMass E

/-- Relative entropy of the noisy vector at signal strength s². -/
def gaussianCost (s : ℝ) (μ ν : Measure E) :=
  ∫ y, entropy (output (scaled (s^2) μ) y) (output (scaled (s^2) ν) y)
    ∂stdGaussian E

theorem bounded_mem (hs : 0 < s) (hη : 0 < η) (hη' : η < 1)
    (hμ : ∀ᵐ x ∂μ, ‖x‖ = 1) (hν : ∀ᵐ x ∂ν, ‖x‖ = 1) :
    Integrable (fun y => weight y *
        signEntropy (η * contrast s μ y) (η * contrast s ν y)) (stdGaussian E) ∧
      0 ≤ boundedCost s η μ ν := by
  have hh (y : E) : 0 ≤ signEntropy (η * contrast s μ y) (η * contrast s ν y) ∧
      signEntropy (η * contrast s μ y) (η * contrast s ν y) ≤ (2*η)^2/(1-η) := by
    have hi {x : ℝ} (hx : |x| ≤ 1) : |η*x| ≤ η := by
      rw [abs_mul, abs_of_pos hη]
      simpa using mul_le_mul_of_nonneg_left hx hη.le
    have h := sign_bounds hη' (hi (contrast_le hs hμ y)) (hi (contrast_le hs hν y))
    exact ⟨h.1,h.2.2⟩
  have hp (y : E) : 0 ≤ weight y := zero_le_one.trans (weight_one y)
  constructor
  · have hm := measurable_contrast (μ := μ) s
    have hn := measurable_contrast (μ := ν) s
    refine ((weight_mem E).mul_const ((2*η)^2/(1-η))).mono' ?_ ?_
    · unfold signEntropy entropy weight
      exact Measurable.aestronglyMeasurable (by fun_prop)
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp y) (hh y).1)]
    exact mul_le_mul_of_nonneg_left (hh y).2 (hp y)
  · exact div_nonneg (integral_nonneg (fun y => mul_nonneg (hp y) (hh y).1))
      (zero_le_one.trans (probeMass_one E))

/-- Uniform entropy comparison between the Gaussian and bounded experiments
for every pair of laws supported on the unit sphere. -/
theorem comparison (hs : 0 < s) (hu : 5*s ≤ 1) (hη : 0 < η) (hη' : η < 1)
    (hμ : ∀ᵐ x ∂μ, ‖x‖ = 1) (hν : ∀ᵐ x ∂ν, ‖x‖ = 1) :
    Integrable (fun y => entropy (output (scaled (s^2) μ) y) (output (scaled (s^2) ν) y))
        (stdGaussian E) ∧
    gaussianCost s μ ν ≤ (4*(1+η)*s^2*probeMass E / η^2) * boundedCost s η μ ν := by
  have hf := (bounded_mem hs hη hη' hμ hν).1.const_mul (4*(1+η)*s^2/η^2)
  have he := pointwise hs hu hη hη' hμ hν
  have hg : Integrable (fun y => entropy (output (scaled (s^2) μ) y)
      (output (scaled (s^2) ν) y)) (stdGaussian E) := by
    refine hf.mono' ?_ ?_
    · have h (ρ : Measure E) [IsProbabilityMeasure ρ] :
          Measurable (output (scaled (s^2) ρ)) := by
        have h' : IsProbabilityMeasure (scaled (s^2) ρ) :=
          (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
        have hm : StronglyMeasurable (fun z : E × E => shift z.2 z.1) :=
          by unfold shift; fun_prop
        exact (hm.integral_prod_right' (ν := scaled (s^2) ρ)).measurable
      have hm := h μ
      have hn := h ν
      unfold entropy
      exact Measurable.aestronglyMeasurable (by fun_prop)
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (entropy_nonneg (output_nonneg _ _) (output_nonneg _ _))]
    exact he y
  refine ⟨hg, (integral_mono hg hf he).trans_eq ?_⟩
  rw [integral_const_mul, boundedCost]
  have hp : 0 < probeMass E := zero_lt_one.trans_le (probeMass_one E)
  field_simp

/-- At sufficiently small signal the comparison coefficient is at most one. -/
theorem less_noisy (hs : 0 < s) (hu : 5*s ≤ 1) (hη : 0 < η) (hη' : η < 1)
    (hc : 4*(1+η)*s^2*probeMass E ≤ η^2)
    (hμ : ∀ᵐ x ∂μ, ‖x‖ = 1) (hν : ∀ᵐ x ∂ν, ‖x‖ = 1) :
    gaussianCost s μ ν ≤ boundedCost s η μ ν :=
  (comparison hs hu hη hη' hμ hν).2.trans
    (mul_le_of_le_one_left (bounded_mem hs hη hη' hμ hν).2
      ((div_le_iff₀ (by positivity)).mpr (by simpa using hc)))

end Mettapedia.ProbabilityTheory.GaussianChannel
