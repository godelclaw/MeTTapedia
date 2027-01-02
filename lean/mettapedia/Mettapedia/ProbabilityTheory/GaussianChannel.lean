import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Hellinger affinity for a short Gaussian observation

A bounded random shift of a standard Gaussian has the same first
contribution to the Hellinger deficit as the deterministic shift by
its mean. We give a dimension independent quartic error in the radius
of the shifts. The input laws can be singular. The proof uses exponential
moments around the midpoint of the two means.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace Mettapedia.ProbabilityTheory.GaussianChannel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {R : ℝ}

/-- Likelihood relative to a standard Gaussian of a shift by x. -/
def shift (x y : E) := exp (⟪x,y⟫ - ‖x‖^2 / 2)

/-- Density after a random shift, with respect to the same Gaussian. -/
def output (μ : Measure E) (y : E) := ∫ x, shift x y ∂μ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma shift_pos (x y : E) : 0 < shift x y := exp_pos _

lemma shift_mass (x : E) : ∫ y, shift x y ∂stdGaussian E = 1 := by
  let L : StrongDual ℝ E := InnerProductSpace.toDual ℝ E x
  have hm := mgf_gaussianReal (X := L) (p := stdGaussian E)
    ⟨L.continuous.aemeasurable, IsGaussian.map_eq_gaussianReal L⟩ 1
  have hl : ‖L‖ = ‖x‖ := (InnerProductSpace.toDual ℝ E).norm_map _
  simp [mgf, variance_dual_stdGaussian, hl] at hm
  simp only [shift, exp_sub, integral_div]
  change (∫ y, exp (L y) ∂stdGaussian E) / _ = _
  rw [hm, div_self (exp_pos _).ne']

/-- A positive exponential with mean-zero exponent and a uniform bound. -/
private theorem centered {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {f : Ω → ℝ} (hf : Integrable f ν)
    (hz : ∫ x, f x ∂ν = 0) {a : ℝ} (ha : a ≤ 1) (hb : ∀ᵐ x ∂ν, |f x| ≤ a) :
    Integrable (fun x => exp (f x)) ν ∧
    1 ≤ ∫ x, exp (f x) ∂ν ∧ (∫ x, exp (f x) ∂ν) ≤ 1 + a^2 := by
  have hi : Integrable (fun x => exp (f x)) ν := by
    refine (integrable_const (exp a)).mono'
      (continuous_exp.comp_aestronglyMeasurable hf.aestronglyMeasurable) ?_
    filter_upwards [hb] with x hx
    simpa only [Real.norm_eq_abs, abs_of_pos (exp_pos _)] using
      exp_le_exp.mpr ((le_abs_self _).trans hx)
  refine ⟨hi, ?_, ?_⟩
  · have h := integral_mono (hf.add (integrable_const 1)) hi (fun x => add_one_le_exp (f x))
    simpa [integral_add hf (integrable_const (1:ℝ)), hz] using h
  · have h := integral_mono_ae hi (hf.add (integrable_const (1 + a^2))) (by
      filter_upwards [hb] with x hx
      simp only [Pi.add_apply]
      have h := (le_abs_self _).trans
        ((Real.abs_exp_sub_one_sub_id_le (hx.trans ha)).trans
          (by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2 : f x ^ 2 ≤ a ^ 2))
      linarith)
    simpa [integral_add hf (integrable_const (1 + a^2)), hz] using h

/-- Integrate a family of positive multiples of Gaussian likelihoods. -/
private lemma average {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] (f : Ω → E) (hf : Measurable f)
    {w : Ω → ℝ} (hw : Integrable w ν) (hmw : Measurable w) (hp : 0 ≤ w) :
    let g := fun y => ∫ x, w x * shift (f x) y ∂ν
    Integrable g (stdGaussian E) ∧ (∫ y, g y ∂stdGaussian E) = ∫ x, w x ∂ν := by
  let F := fun (x : Ω) (y : E) => w x * shift (f x) y
  have h (x : Ω) : ∫ y, F x y ∂stdGaussian E = w x := by
    simp [F, integral_const_mul, shift_mass]
  have hi : Integrable (Function.uncurry F) (ν.prod (stdGaussian E)) := by
    have hm : AEStronglyMeasurable (Function.uncurry F) (ν.prod (stdGaussian E)) := by
      exact (hmw.comp measurable_fst).aestronglyMeasurable.mul
        (show Measurable (fun p : Ω × E => shift (f p.1) p.2) by
          unfold shift; fun_prop).aestronglyMeasurable
    rw [integrable_prod_iff hm]
    constructor
    · exact .of_forall fun x => (show Integrable (shift (f x)) (stdGaussian E) by
        by_contra hn
        simpa [integral_undef hn] using shift_mass (f x)).const_mul (w x)
    · have hpos (x : Ω) (y : E) : ‖F x y‖ = F x y :=
        Real.norm_of_nonneg (mul_nonneg (hp x) (shift_pos _ _).le)
      simpa only [Function.uncurry_apply_pair, hpos, h] using hw
  refine ⟨hi.integral_prod_right, ?_⟩
  change (∫ y, ∫ x, F x y ∂ν ∂stdGaussian E) = _
  rw [← integral_integral_swap hi]
  simp only [h]

lemma output_mass (μ : Measure E) [IsProbabilityMeasure μ] :
    Integrable (output μ) (stdGaussian E) ∧ (∫ y, output μ y ∂stdGaussian E) = 1 := by
  unfold output
  simpa using average (ν := μ) id measurable_id
    (integrable_const 1) measurable_const (fun _ => zero_le_one)

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsProbabilityMeasure μ] in
lemma output_nonneg (μ : Measure E) (y : E) : 0 ≤ output μ y :=
  integral_nonneg fun x => (shift_pos x y).le

private def cost (a z x y : E) : ℝ :=
  ⟪z-a, (x-a)+(y-a)⟫ + ⟪x-a, y-a⟫

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma cost_le {a z x y : E} (ha : ‖a‖ ≤ R) (hz : ‖z‖ ≤ R)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    |cost a z x y| ≤ 12*R^2 := by
  have hd {w : E} (h : ‖w‖ ≤ R) : ‖w-a‖ ≤ 2*R := by
    linarith only [norm_sub_le w a, ha, h]
  have hR := (norm_nonneg _).trans ha
  have hp := hd hx
  have hq := hd hy
  have ht := hd hz
  have hs : ‖x-a+(y-a)‖ ≤ 4*R := by linarith only [norm_add_le (x-a) (y-a), hp, hq]
  calc
    _ ≤ ‖z-a‖ * ‖x-a+(y-a)‖ + ‖x-a‖ * ‖y-a‖ :=
      (abs_add_le ..).trans (add_le_add (abs_real_inner_le_norm ..) (abs_real_inner_le_norm ..))
    _ ≤ 2*R*(4*R) + 2*R*(2*R) := by gcongr
    _ = _ := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma shift_ratio (a z x y v : E) :
    shift z v * (shift x v / shift a v * (shift y v / shift a v)) =
      exp (cost a z x y) * shift (z + (x-a) + (y-a)) v := by
  simp only [shift, cost, ← exp_sub, ← exp_add]
  congr 1
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_comm y x, real_inner_comm a x, real_inner_comm a y,
    real_inner_comm z x, real_inner_comm z y, real_inner_comm z a]
  ring

private lemma moment {ν : Measure E} [IsProbabilityMeasure ν] {a z : E}
    (hR : 12*R^2 ≤ 1) (ha : ‖a‖ ≤ R) (hz : ‖z‖ ≤ R)
    (hx : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (hy : ∀ᵐ y ∂ν, ‖y‖ ≤ R)
    (hm : ∫ x, x ∂μ = a) (hn : ∫ y, y ∂ν = a) :
    let F := fun v => shift z v * (output μ v / shift a v * (output ν v / shift a v))
    Integrable F (stdGaussian E) ∧ 1 ≤ ∫ v, F v ∂stdGaussian E ∧
        (∫ v, F v ∂stdGaussian E) ≤ 1 + (12*R^2)^2 := by
  let c : E × E → ℝ := fun p => cost a z p.1 p.2
  have hcm : Measurable c := by unfold c cost; fun_prop
  have hcb : ∀ᵐ p ∂μ.prod ν, |c p| ≤ 12*R^2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx,
      Measure.quasiMeasurePreserving_snd.ae hy] with p hp hq
    exact cost_le ha hz hp hq
  have hci : Integrable c (μ.prod ν) :=
    (integrable_const (12*R^2)).mono' hcm.aestronglyMeasurable hcb
  have hi {ρ : Measure E} [IsProbabilityMeasure ρ] (h : ∀ᵐ x ∂ρ, ‖x‖ ≤ R) :
      Integrable (fun x => x) ρ :=
    (integrable_const R).mono' measurable_id.aestronglyMeasurable h
  have hcz : ∫ p, c p ∂μ.prod ν = 0 := by
    rw [integral_prod c hci]
    have hi' : Integrable (fun y => y-a) ν := (hi hy).sub (integrable_const a)
    have hzi : (∫ y, y - a ∂ν) = 0 := by simp [integral_sub (hi hy) (integrable_const a), hn]
    have he (x : E) : ∫ y, c (x,y) ∂ν = ⟪z-a,x-a⟫ := by
      simp only [c, cost, inner_add_right]
      have h₁ := hi'.const_inner (𝕜 := ℝ) (z-a)
      have h₂ := hi'.const_inner (𝕜 := ℝ) (x-a)
      have h₀ : Integrable (fun _ : E => ⟪z-a,x-a⟫) ν := integrable_const _
      rw [integral_add (h₀.fun_add h₁) h₂, integral_add h₀ h₁]
      simp [integral_inner (𝕜 := ℝ) hi', hzi]
    simp only [he]
    have hi'' : Integrable (fun x => x-a) μ := (hi hx).sub (integrable_const a)
    rw [integral_inner (𝕜 := ℝ) hi'', integral_sub (hi hx) (integrable_const a)]
    simp [hm]
  obtain ⟨hw,hw1,hw2⟩ := centered hci hcz hR hcb
  let f : E × E → E := fun p => z + (p.1-a) + (p.2-a)
  obtain ⟨hfi, hfe⟩ := average f (by unfold f; fun_prop) hw
    (continuous_exp.measurable.comp hcm) (fun p => (exp_pos _).le)
  have he (v : E) :
      (∫ p, exp (c p) * shift (f p) v ∂μ.prod ν) =
        shift z v * (output μ v / shift a v * (output ν v / shift a v)) := by
    simp only [f, c, ← shift_ratio, integral_const_mul, output]
    rw [integral_prod_mul (fun x => shift x v / shift a v) (fun y => shift y v / shift a v),
      integral_div, integral_div]
  simp only [he] at hfi hfe
  exact ⟨hfi, hw1.trans hfe.ge, hfe.le.trans hw2⟩

private structure Moments {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (w f : Ω → ℝ) (ε : ℝ) : Prop where
  nonneg : 0 ≤ f
  first : Integrable (fun x => w x * f x) ρ
  second : Integrable (fun x => w x * (f x * f x)) ρ
  lo : 1 ≤ ∫ x, w x * f x ∂ρ
  hi : (∫ x, w x * f x ∂ρ) ≤ 1 + ε
  hi₂ : (∫ x, w x * (f x * f x) ∂ρ) ≤ 1 + ε

private lemma moments {a z : E}
    (hR : 12*R^2 ≤ 1) (ha : ‖a‖ ≤ R) (hz : ‖z‖ ≤ R)
    (hx : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (hm : ∫ x, x ∂μ = a) :
    Moments (stdGaussian E) (shift z) (fun v => output μ v / shift a v) ((12*R^2)^2) := by
  obtain ⟨hf, hlo, hhi⟩ := moment (ν := Measure.dirac a) hR ha hz hx
    (by simpa using ha) hm (by simp)
  have he (v : E) : output (Measure.dirac a) v / shift a v = 1 := by
    rw [output, integral_dirac, div_self (shift_pos _ _).ne']
  simp only [he, mul_one] at hf hlo hhi
  obtain ⟨hg, -, hhi₂⟩ := moment hR ha hz hx hx hm hm
  exact ⟨fun v => div_nonneg (output_nonneg μ v) (shift_pos _ _).le, hf, hg, hlo, hhi, hhi₂⟩

private lemma root_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ (a+b)/2 - √(a*b) ∧ (a+b)/2 - √(a*b) ≤ (a-1)^2+(b-1)^2 := by
  have hc {x : ℝ} (hx : 0 ≤ x) : (√x-1)^2 ≤ (x-1)^2 := by
    calc
      _ ≤ (√x-1)^2 * (√x+1)^2 :=
        le_mul_of_one_le_right (sq_nonneg _) (by nlinarith [sqrt_nonneg x])
      _ = _ := by rw [← mul_pow, show (√x-1)*(√x+1) = (√x)^2 - 1 by ring, sq_sqrt hx]
  rw [Real.sqrt_mul ha]
  constructor
  · nlinarith [sq_sqrt ha, sq_sqrt hb, sq_nonneg (√a-√b)]
  · nlinarith [hc ha, hc hb, sq_sqrt ha, sq_sqrt hb, sq_nonneg (√a+√b-2)]

private lemma root_average {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {w f g : Ω → ℝ} {ε : ℝ} (hw : 0 ≤ w) (hi : Integrable w ρ)
    (hm : ∫ x, w x ∂ρ = 1) (hf : Moments ρ w f ε) (hg : Moments ρ w g ε) :
    |(∫ x, √(w x * f x * (w x * g x)) ∂ρ) - 1| ≤ 2*ε := by
  let L := fun x => (w x * f x + w x * g x)/2
  let D := fun h : Ω → ℝ => fun x => w x * (h x-1)^2
  have hd {h : Ω → ℝ} (hh : Moments ρ w h ε) :
      Integrable (D h) ρ ∧ (∫ x, D h x ∂ρ) ≤ ε := by
    have he : D h = fun x => w x * (h x * h x) - 2 * (w x * h x) + w x := by
      ext; unfold D; ring
    rw [he]
    refine ⟨(hh.second.sub (hh.first.const_mul _)).add hi, ?_⟩
    rw [integral_add (f := fun x => w x * (h x * h x) - 2 * (w x * h x))
      (hh.second.sub (hh.first.const_mul 2)) hi,
      integral_sub hh.second (hh.first.const_mul 2), integral_const_mul, hm]
    linarith only [hh.hi₂, hh.lo]
  have hl : Integrable L ρ := (hf.first.add hg.first).div_const _
  have hev : ∫ x, L x ∂ρ = ((∫ x, w x * f x ∂ρ) + ∫ x, w x * g x ∂ρ)/2 := by
    unfold L
    rw [integral_div, integral_add hf.first hg.first]
  let J := fun x => √(w x * f x * (w x * g x))
  have h (x : Ω) : 0 ≤ L x - J x ∧ L x - J x ≤ D f x + D g x := by
    have hs : J x = w x * √(f x * g x) := by
      unfold J
      rw [show w x * f x * (w x * g x) = w x ^ 2 * (f x * g x) by ring,
        Real.sqrt_mul (sq_nonneg _), sqrt_sq (hw x)]
    rw [hs]
    have hr := root_le (hf.nonneg x) (hg.nonneg x)
    unfold L D
    exact ⟨by linarith only [mul_nonneg (hw x) hr.1],
      by linarith only [mul_le_mul_of_nonneg_left hr.2 (hw x)]⟩
  have hj : Integrable J ρ := by
    refine hl.mono' (continuous_sqrt.comp_aestronglyMeasurable
      (hf.first.aestronglyMeasurable.mul hg.first.aestronglyMeasurable)) ?_
    exact .of_forall fun x => by
      rw [Real.norm_of_nonneg (show 0 ≤ J x from sqrt_nonneg _)]
      linarith only [(h x).1]
  have hu := integral_mono hj hl (fun x => sub_nonneg.mp (h x).1)
  have hv := integral_mono (hl.sub hj) ((hd hf).1.add (hd hg).1) (fun x => (h x).2)
  simp only [Pi.sub_apply, Pi.add_apply] at hv
  rw [integral_sub hl hj, integral_add (hd hf).1 (hd hg).1] at hv
  change |(∫ x, J x ∂ρ) - 1| ≤ _
  rw [abs_le]
  constructor <;> linarith only [hu,hv,hev,hf.hi,hg.hi,hf.lo,hg.lo,(hd hf).2,(hd hg).2]

/-- Affinity of the two output distributions. -/
def affinity (μ ν : Measure E) : ℝ :=
  ∫ y, √(output μ y * output ν y) ∂stdGaussian E

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma midpoint (a b v : E) (x y : ℝ) :
    let z := (2:ℝ)⁻¹ • (a+b)
    √(shift z v * (x / shift a v) * (shift z v * (y / shift b v))) =
      exp (‖a-b‖^2/8) * √(x*y) := by
  intro z
  have he : shift z v * shift z v / (shift a v * shift b v) = (exp (‖a-b‖^2/8))^2 := by
    simp only [shift, sq (exp _), ← exp_add, ← exp_sub]
    congr 1
    unfold z
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm b a]
    ring
  rw [show shift z v * (x / shift a v) * (shift z v * (y / shift b v)) =
        shift z v * shift z v / (shift a v * shift b v) * (x*y) by ring, he,
      Real.sqrt_mul (sq_nonneg _), sqrt_sq (exp_pos _).le]

/-- Comparison to the Gaussian with the same mean. The bound is uniform
over the dimension and all input laws supported in the indicated ball. -/
theorem midpoint_estimate {ν : Measure E} [IsProbabilityMeasure ν]
    (hR : 12*R^2 ≤ 1) (hx : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (hy : ∀ᵐ y ∂ν, ‖y‖ ≤ R) :
    |exp (‖(∫ x, x ∂μ) - ∫ y, y ∂ν‖^2/8) * affinity μ ν - 1| ≤ 288 * R^4 := by
  let a := ∫ x, x ∂μ
  let b := ∫ y, y ∂ν
  let z := (2:ℝ)⁻¹ • (a+b)
  have ha : ‖a‖ ≤ R := by simpa [a] using norm_integral_le_of_norm_le_const hx
  have hb : ‖b‖ ≤ R := by simpa [b] using norm_integral_le_of_norm_le_const hy
  have hz : ‖z‖ ≤ R := by
    unfold z
    rw [norm_smul]
    norm_num
    linarith only [norm_add_le a b, ha, hb]
  have hi : Integrable (shift z) (stdGaussian E) := by
    by_contra hn
    simpa [integral_undef hn] using shift_mass z
  have ht := root_average (fun x => (shift_pos z x).le) hi (shift_mass z)
    (moments hR ha hz hx rfl) (moments hR hb hz hy rfl)
  unfold z at ht
  simp only [midpoint, integral_const_mul] at ht
  rw [show 288 * R^4 = 2 * (12*R^2)^2 by ring]
  exact ht

/-- The locally quadratic term of the Hellinger deficit with a uniform
quartic remainder. Scaling the input vectors by the square root of the
observation strength gives an error quadratic in that strength. -/
theorem deficit {ν : Measure E} [IsProbabilityMeasure ν]
    (hR : 12*R^2 ≤ 1) (hx : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (hy : ∀ᵐ y ∂ν, ‖y‖ ≤ R) :
    |1 - affinity μ ν - ‖(∫ x, x ∂μ) - ∫ y, y ∂ν‖^2/8| ≤ 289 * R^4 := by
  let t := ‖(∫ x, x ∂μ) - ∫ y, y ∂ν‖^2/8
  have ht : 0 ≤ t := by unfold t; positivity
  have ha : ‖∫ x, x ∂μ‖ ≤ R := by simpa using norm_integral_le_of_norm_le_const hx
  have hb : ‖∫ y, y ∂ν‖ ≤ R := by simpa using norm_integral_le_of_norm_le_const hy
  have hu : t ≤ R^2 := by
    have hs := (norm_sub_le _ _).trans (add_le_add ha hb)
    unfold t
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hs 2, sq_nonneg R]
  have hv : |-t| ≤ 1 := by rw [abs_neg, abs_of_nonneg ht]; linarith
  have he : |exp (-t) - 1 - -t| ≤ R^4 := by
    refine (Real.abs_exp_sub_one_sub_id_le hv).trans ?_
    rw [neg_sq, show R^4 = (R^2)^2 by ring]
    exact pow_le_pow_left₀ ht hu 2
  have hf : |affinity μ ν - exp (-t)| ≤ 288 * R^4 := by
    rw [show affinity μ ν - exp (-t) = exp (-t) * (exp t * affinity μ ν - 1) by
          rw [mul_sub, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero]; ring,
        abs_mul, abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr ht))).trans
      (midpoint_estimate hR hx hy)
  change |1 - affinity μ ν - t| ≤ _
  rw [abs_le] at he hf ⊢
  constructor <;> linarith only [he.1,he.2,hf.1,hf.2]

/-- Input scaling for an observation of strength h. -/
def scaled (h : ℝ) (μ : Measure E) := μ.map (fun x => √h • x)

omit [FiniteDimensional ℝ E] [IsProbabilityMeasure μ] in
private lemma scaled_radius {h : ℝ} (hb : ∀ᵐ x ∂μ, ‖x‖ ≤ R) :
    ∀ᵐ x ∂scaled h μ, ‖x‖ ≤ √h * R := by
  apply ae_map_iff (by fun_prop : AEMeasurable (fun x : E => √h • x) μ)
    (measurableSet_le (by fun_prop) measurable_const) |>.mpr
  filter_upwards [hb] with x hx
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
    using mul_le_mul_of_nonneg_left hx (sqrt_nonneg h)

private lemma scaled_mean (h : ℝ) (μ : Measure E) :
    ∫ x, x ∂scaled h μ = √h • ∫ x, x ∂μ := by
  unfold scaled
  rw [integral_map (by fun_prop) (by fun_prop : AEStronglyMeasurable (fun x : E => x) _)]
  exact integral_smul _ _

/-- Adding a weak observation gives a uniform second order error,
including for the two conditional input laws at any earlier signal. -/
theorem step {ν : Measure E} [IsProbabilityMeasure ν]
    {h : ℝ} (hh : 0 ≤ h) (hR : 12*h*R^2 ≤ 1)
    (hx : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (hy : ∀ᵐ y ∂ν, ‖y‖ ≤ R) :
    |1 - affinity (scaled h μ) (scaled h ν) -
      h * (‖(∫ x, x ∂μ) - ∫ y, y ∂ν‖^2/8)| ≤ 289 * h^2 * R^4 := by
  have : IsProbabilityMeasure (scaled h μ) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have : IsProbabilityMeasure (scaled h ν) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have he : 12 * (√h * R)^2 ≤ 1 := by rw [mul_pow, sq_sqrt hh, ← mul_assoc]; exact hR
  have ht := deficit he (scaled_radius hx) (scaled_radius hy)
  rw [scaled_mean, scaled_mean, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _), mul_pow, sq_sqrt hh, mul_pow, show (√h)^4 = h^2 by
      rw [show (√h)^4 = ((√h)^2)^2 by ring, sq_sqrt hh]] at ht
  simpa only [mul_assoc, mul_div_assoc] using ht

section Observation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Posterior mean of a vector given the record. -/
def mean (κ : Kernel Ω E) (x : Ω) : E := ∫ y, y ∂κ x

/-- Cost of predicting a vector from the same observation under
two competing laws. -/
def price (κ η : Kernel Ω E) (x : Ω) := ‖mean κ x - mean η x‖^2 / 8

/-- Conditional affinity of the added Gaussian observation. -/
def overlap (κ η : Kernel Ω E) (h : ℝ) (x : Ω) :=
  affinity (scaled h (κ x)) (scaled h (η x))

variable (κ η : Kernel Ω E) [IsMarkovKernel κ] [IsMarkovKernel η]

private theorem measurable_output (h : ℝ) :
    Measurable fun p : Ω × E => output (scaled h (κ p.1)) p.2 := by
  let M : Kernel (Ω × E) E := κ.comap Prod.fst measurable_fst
  let f := fun (p : Ω × E) (z : E) => shift (√h • z) p.2
  have hm : StronglyMeasurable (Function.uncurry f) := by
    refine Measurable.stronglyMeasurable ?_
    unfold Function.uncurry f shift
    fun_prop
  convert (hm.integral_kernel_prod_right (κ := M)).measurable using 1
  funext p
  unfold output scaled
  rw [integral_map (by fun_prop) (by unfold shift; fun_prop)]
  rfl

theorem overlap_measurable (h : ℝ) : Measurable (overlap κ η h) := by
  have hm := continuous_sqrt.measurable.comp
    ((measurable_output κ h).mul (measurable_output η h))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

omit [IsMarkovKernel κ] [IsMarkovKernel η] in
theorem price_measurable : Measurable (price κ η) := by
  have h (K : Kernel Ω E) : Measurable (mean K) :=
    (stronglyMeasurable_id.integral_kernel (κ := K)).measurable
  unfold price
  fun_prop

theorem affinity_mem (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    affinity μ ν ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun _ => sqrt_nonneg _), ?_⟩
  let g := fun y => (output μ y + output ν y) / 2
  have hi : Integrable g (stdGaussian E) :=
    ((output_mass μ).1.add (output_mass ν).1).div_const 2
  have hg (y : E) : √(output μ y * output ν y) ≤ g y :=
    sub_nonneg.mp (root_le (output_nonneg μ y) (output_nonneg ν y)).1
  have hint : Integrable (fun y => √(output μ y * output ν y)) (stdGaussian E) := by
    refine hi.mono' (continuous_sqrt.comp_aestronglyMeasurable
      ((output_mass μ).1.aestronglyMeasurable.mul (output_mass ν).1.aestronglyMeasurable)) ?_
    exact .of_forall fun y => by
      simpa only [Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hg y
  refine (integral_mono hint hi hg).trans ?_
  unfold g
  rw [integral_div, integral_add (output_mass μ).1 (output_mass ν).1,
    (output_mass μ).2,(output_mass ν).2]
  norm_num

/-- The measure on records can be the geometric mean of the two record
densities. It need not have total mass one. -/
theorem observation {ρ : Measure Ω} [IsFiniteMeasure ρ]
    {h : ℝ} (hh : 0 ≤ h) (hR : 12*h*R^2 ≤ 1)
    (hx : ∀ᵐ x ∂ρ, ∀ᵐ z ∂κ x, ‖z‖ ≤ R)
    (hy : ∀ᵐ x ∂ρ, ∀ᵐ z ∂η x, ‖z‖ ≤ R) :
    |ρ.real Set.univ - (∫ x, overlap κ η h x ∂ρ) - h * ∫ x, price κ η x ∂ρ| ≤
      289 * h^2 * R^4 * ρ.real Set.univ := by
  have hi : Integrable (overlap κ η h) ρ := by
    refine (integrable_const 1).mono' (overlap_measurable κ η h).aestronglyMeasurable ?_
    filter_upwards with x
    have : IsProbabilityMeasure (scaled h (κ x)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    have : IsProbabilityMeasure (scaled h (η x)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    have hb : overlap κ η h x ∈ Set.Icc (0:ℝ) 1 := affinity_mem _ _
    rw [Real.norm_of_nonneg hb.1]
    exact hb.2
  have hj : Integrable (price κ η) ρ := by
    refine (integrable_const (R^2)).mono' (price_measurable κ η).aestronglyMeasurable ?_
    filter_upwards [hx, hy] with x hs ht
    have hk : ‖mean κ x‖ ≤ R := by simpa [mean] using norm_integral_le_of_norm_le_const hs
    have hl : ‖mean η x‖ ≤ R := by simpa [mean] using norm_integral_le_of_norm_le_const ht
    unfold price
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith only [sq_nonneg R, pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add hk hl)) 2]
  have hb : ∀ᵐ x ∂ρ, ‖1 - overlap κ η h x - h * price κ η x‖ ≤ 289 * h^2 * R^4 := by
    filter_upwards [hx,hy] with x hs ht
    rw [Real.norm_eq_abs]
    exact step hh hR hs ht
  have hm := norm_integral_le_of_norm_le_const hb
  rw [integral_sub (f := fun x => 1 - overlap κ η h x) ((integrable_const (1:ℝ)).sub hi)
      (hj.const_mul h),
    integral_sub (integrable_const 1) hi, integral_const, smul_eq_mul, mul_one,
    integral_const_mul, Real.norm_eq_abs] at hm
  exact hm

open Finset in
/-- Summing over any finite partition of the Gaussian observations.
Each record measure represents the overlap before the next observation.
The consistency identity is needed only for its total mass. -/
theorem partition (n : ℕ) (h : ℕ → ℝ)
    (ρ : ℕ → Measure Ω) [∀ i, IsFiniteMeasure (ρ i)]
    (K H : ℕ → Kernel Ω E) [∀ i, IsMarkovKernel (K i)] [∀ i, IsMarkovKernel (H i)]
    (hh : ∀ i < n, 0 ≤ h i) (hR : ∀ i < n, 12*h i*R^2 ≤ 1)
    (hx : ∀ i < n, ∀ᵐ x ∂ρ i, ∀ᵐ z ∂K i x, ‖z‖ ≤ R)
    (hy : ∀ i < n, ∀ᵐ x ∂ρ i, ∀ᵐ z ∂H i x, ‖z‖ ≤ R)
    (hm : ∀ i < n, (ρ i).real Set.univ ≤ 1)
    (he : ∀ i < n, (∫ x, overlap (K i) (H i) (h i) x ∂ρ i) = (ρ (i+1)).real Set.univ) :
    |(ρ 0).real Set.univ - (ρ n).real Set.univ -
      ∑ i ∈ range n, h i * ∫ x, price (K i) (H i) x ∂ρ i| ≤
      289 * R^4 * ∑ i ∈ range n, (h i)^2 := by
  let m := fun i => (ρ i).real Set.univ
  rw [← sum_range_sub' m n, ← sum_sub_distrib, Finset.mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro i hi
  have hi' := mem_range.mp hi
  have hp := observation (K i) (H i) (hh i hi') (hR i hi') (hx i hi') (hy i hi')
  rw [he i hi'] at hp
  refine hp.trans ((mul_le_of_le_one_right (by positivity) (hm i hi')).trans ?_)
  exact le_of_eq (by ring)

end Observation

end Mettapedia.ProbabilityTheory.GaussianChannel
