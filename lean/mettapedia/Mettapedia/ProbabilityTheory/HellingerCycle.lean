import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Hellinger affinities of cyclically joined pairs

An observed pair is obtained by integrating two intermediate records.
A lower product estimate after joining records in opposite directions
bounds the cycle integral of the square roots of the pair densities.
Square roots are taken after integration. The pair weights may vanish
on rejected records.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace Mettapedia.ProbabilityTheory.HellingerCycle

variable {ι X Y Z : Type*} [Fintype ι]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- At fixed observations the two orientations use independent copies
of the intermediate records. -/
theorem join_fixed (μ : Measure Y) (ν : Measure Z) [SigmaFinite μ] [SigmaFinite ν]
    (p : ι → Y → Z → ℝ) (F : (ι → Y) → ℝ) (G : (ι → Z) → ℝ)
    (hp : ∀ i y z, 0 ≤ p i y z)
    (hf : ∀ y, 0 ≤ F y) (hg : ∀ z, 0 ≤ G z)
    (if' : Integrable F (Measure.pi fun _ => μ))
    (ig : Integrable G (Measure.pi fun _ => ν))
    (c : ℝ)
    (h : ∀ y z, c^2 * (∏ i, p i (y i) (z i)) ≤ F y * G z) :
    c * (∏ i, Real.sqrt (∫ y, ∫ z, p i y z ∂ν ∂μ)) ≤
      ((∫ y, F y ∂Measure.pi (fun _ => μ)) + (∫ z, G z ∂Measure.pi (fun _ => ν))) / 2 := by
  let m := Measure.pi fun _ : ι => μ
  let n := Measure.pi fun _ : ι => ν
  have hh (y : ι → Y) : c^2 * (∏ i, ∫ z, p i (y i) z ∂ν) ≤ F y * ∫ z, G z ∂n := by
    rw [← integral_fintype_prod_eq_prod (μ := fun _ => ν) (fun i z => p i (y i) z),
      ← integral_const_mul, ← integral_const_mul]
    exact integral_mono_of_nonneg
      (.of_forall fun z => mul_nonneg (sq_nonneg c) (Finset.prod_nonneg (fun i _ => hp i _ _)))
      (ig.const_mul (F y)) (.of_forall (h y))
  have hl : c^2 * (∏ i, ∫ y, ∫ z, p i y z ∂ν ∂μ) ≤
      (∫ y, F y ∂m) * ∫ z, G z ∂n := by
    rw [← integral_fintype_prod_eq_prod (μ := fun _ => μ) (fun i y => ∫ z, p i y z ∂ν),
      ← integral_const_mul, ← integral_mul_const]
    exact integral_mono_of_nonneg
      (.of_forall fun y => mul_nonneg (sq_nonneg c)
        (Finset.prod_nonneg (fun i _ => integral_nonneg (hp i (y i)))))
      (if'.mul_const _) (.of_forall hh)
  have h₁ : 0 ≤ ∫ y, F y ∂m := integral_nonneg hf
  have h₂ : 0 ≤ ∫ z, G z ∂n := integral_nonneg hg
  have h₃ (i : ι) : 0 ≤ ∫ y, ∫ z, p i y z ∂ν ∂μ :=
    integral_nonneg (fun y => integral_nonneg (hp i y))
  refine le_of_sq_le_sq ?_ (div_nonneg (add_nonneg h₁ h₂) (by norm_num))
  rw [mul_pow, ← Finset.prod_pow]
  simp_rw [Real.sq_sqrt (h₃ _)]
  refine hl.trans ?_
  rw [div_pow]
  change _ ≤ ((∫ y, F y ∂m) + (∫ z, G z ∂n)) ^ 2 / 2 ^ 2
  nlinarith only [sq_nonneg ((∫ y, F y ∂m) - (∫ z, G z ∂n))]

/-- Integrate a product of pointwise square roots around the specified edges. -/
def cycle (κ : Measure X) (τ : ι → ι) (p : X → X → ℝ) : ℝ :=
  ∫ x : ι → X, ∏ i, Real.sqrt (p (x i) (x (τ i))) ∂Measure.pi (fun _ => κ)

/-- A comparison on whole records implies an upper bound on the cycle
of the observed joint weights. Cutting and joining can have a multiplicative
cost, with the two orientations contributing equal total mass. -/
theorem join (κ : Measure X) (μ : Measure Y) (ν : Measure Z)
    [SigmaFinite μ] [SigmaFinite ν] (τ : ι → ι)
    (p : X → X → Y → Z → ℝ)
    (F : (ι → X) → (ι → Y) → ℝ) (G : (ι → X) → (ι → Z) → ℝ)
    (hp : ∀ a b y z, 0 ≤ p a b y z)
    (hf : ∀ x y, 0 ≤ F x y) (hg : ∀ x z, 0 ≤ G x z)
    (if' : ∀ x, Integrable (F x) (Measure.pi fun _ => μ))
    (ig : ∀ x, Integrable (G x) (Measure.pi fun _ => ν))
    (iF : Integrable (fun x => ∫ y, F x y ∂Measure.pi (fun _ => μ))
      (Measure.pi fun _ => κ))
    (iG : Integrable (fun x => ∫ z, G x z ∂Measure.pi (fun _ => ν))
      (Measure.pi fun _ => κ))
    (c M : ℝ) (hc : 0 ≤ c)
    (hF : (∫ x, ∫ y, F x y ∂Measure.pi (fun _ => μ) ∂Measure.pi (fun _ => κ)) = M)
    (hG : (∫ x, ∫ z, G x z ∂Measure.pi (fun _ => ν) ∂Measure.pi (fun _ => κ)) = M)
    (h : ∀ x : ι → X, ∀ y : ι → Y, ∀ z : ι → Z,
      c^2 * (∏ i, p (x i) (x (τ i)) (y i) (z i)) ≤ F x y * G x z) :
    c * cycle κ τ (fun a b => ∫ y, ∫ z, p a b y z ∂ν ∂μ) ≤ M := by
  unfold cycle
  rw [← integral_const_mul]
  have h₀ (x : ι → X) := join_fixed μ ν (fun i => p (x i) (x (τ i))) (F x) (G x)
    (fun i => hp _ _) (hf x) (hg x) (if' x) (ig x) c (h x)
  refine (integral_mono_of_nonneg ?_ ((iF.add iG).div_const 2) (.of_forall h₀)).trans ?_
  · exact .of_forall fun _ => mul_nonneg hc (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
  · simp only [Pi.add_apply, integral_div, integral_add iF iG, hF, hG]
    linarith

/-- An observation can increase the Hellinger affinity. The integrals
range over a conditional law of the unobserved variable. -/
theorem observe {μ : Measure X} {p q : X → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (ip : Integrable p μ) (iq : Integrable q μ) :
    (∫ x, Real.sqrt (p x) * Real.sqrt (q x) ∂μ) ≤
      Real.sqrt (∫ x, p x ∂μ) * Real.sqrt (∫ x, q x ∂μ) := by
  have ha : Integrable (fun x => Real.sqrt (p x) * Real.sqrt (q x)) μ := by
    refine (ip.add iq).mono' ((Real.continuous_sqrt.comp_aestronglyMeasurable ip.aestronglyMeasurable).mul
      (Real.continuous_sqrt.comp_aestronglyMeasurable iq.aestronglyMeasurable))
      (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    simp only [Pi.add_apply]
    nlinarith only [Real.sq_sqrt (hp x), Real.sq_sqrt (hq x),
      sq_nonneg (Real.sqrt (p x) - Real.sqrt (q x)), hp x, hq x]
  have hh (t : ℝ) : 0 ≤ (∫ x, p x ∂μ) * (t * t) +
      (2 * ∫ x, Real.sqrt (p x) * Real.sqrt (q x) ∂μ) * t + ∫ x, q x ∂μ := by
    rw [← integral_mul_const, ← integral_const_mul, ← integral_mul_const,
      ← integral_add (ip.mul_const _) ((ha.const_mul _).mul_const _),
      ← integral_add (f := fun x => p x * (t*t) + 2 * (Real.sqrt (p x) * Real.sqrt (q x)) * t)
        ((ip.mul_const _).add ((ha.const_mul _).mul_const _)) iq]
    refine integral_nonneg fun x => ?_
    change 0 ≤ p x * (t*t) + 2 * (Real.sqrt (p x) * Real.sqrt (q x)) * t + q x
    refine (sq_nonneg (Real.sqrt (p x) * t + Real.sqrt (q x))).trans_eq ?_
    rw [add_sq, mul_pow, Real.sq_sqrt (hp x), Real.sq_sqrt (hq x)]
    ring
  have hd := discrim_le_zero hh
  unfold discrim at hd
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (integral_nonneg hp), Real.sq_sqrt (integral_nonneg hq)]
  linarith

/-- The rise in the squared norm of the affinity kernel controls the
squared norm of the pointwise loss. No operator ordering is needed. -/
theorem loss {μ : Measure X} {A B : X → ℝ}
    (hb : ∀ x, 0 ≤ B x) (h : ∀ x, B x ≤ A x)
    (ia : Integrable (fun x => A x ^ 2) μ) (ib : Integrable (fun x => B x ^ 2) μ) :
    (∫ x, (A x - B x) ^ 2 ∂μ) ≤ (∫ x, A x ^ 2 ∂μ) - ∫ x, B x ^ 2 ∂μ := by
  rw [← integral_sub ia ib]
  refine integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _)
    (ia.sub ib) (.of_forall fun x => ?_)
  change (A x - B x) ^ 2 ≤ A x ^ 2 - B x ^ 2
  nlinarith only [mul_nonneg (hb x) (sub_nonneg.mpr (h x))]

/-- In the constant row mass normalization, the two terms in the
covariance have equal mass. A common upper bound by the observed
affinity therefore controls the full variation of their difference. -/
theorem matched_loss {μ : Measure X} [IsProbabilityMeasure μ] {A B G : X → ℝ}
    (hb : ∀ x, 0 ≤ B x) (h : ∀ x, B x ≤ A x) (hg : ∀ x, G x ≤ A x)
    (ia : Integrable A μ) (ib : Integrable B μ) (ig : Integrable G μ)
    (ia₂ : Integrable (fun x => A x ^ 2) μ) (ib₂ : Integrable (fun x => B x ^ 2) μ)
    (hm : (∫ x, G x ∂μ) = ∫ x, B x ∂μ) :
    (∫ x, |B x - G x| ∂μ) ≤
      2 * Real.sqrt ((∫ x, A x ^ 2 ∂μ) - ∫ x, B x ^ 2 ∂μ) := by
  have id₂ : Integrable (fun x => (A x - B x) ^ 2) μ := by
    refine (ia₂.sub ib₂).mono' ((ia.sub ib).aestronglyMeasurable.pow 2)
      (.of_forall fun x => ?_)
    change ‖(A x - B x) ^ 2‖ ≤ A x ^ 2 - B x ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith only [mul_nonneg (hb x) (sub_nonneg.mpr (h x))]
  have hh := observe (fun x => sq_nonneg (A x - B x)) (fun _ => zero_le_one)
    id₂ (integrable_const 1)
  simp only [Real.sqrt_sq (sub_nonneg.mpr (h _)), Real.sqrt_one, mul_one,
    integral_const, probReal_univ, one_smul] at hh
  have hc : (∫ x, |B x - G x| ∂μ) ≤ ∫ x, (A x - B x) + (A x - G x) ∂μ := by
    refine integral_mono_of_nonneg (.of_forall fun x => abs_nonneg _)
      ((ia.sub ib).add (ia.sub ig)) (.of_forall fun x => ?_)
    change |B x - G x| ≤ (A x - B x) + (A x - G x)
    exact abs_le.mpr ⟨by linarith [hg x], by linarith [h x]⟩
  rw [integral_add (f := fun x => A x - B x) (g := fun x => A x - G x)
    (ia.sub ib) (ia.sub ig), integral_sub ia ib, integral_sub ia ig, hm] at hc
  rw [integral_sub ia ib] at hh
  linarith only [hc, hh, Real.sqrt_le_sqrt (loss hb h ia₂ ib₂)]

end Mettapedia.ProbabilityTheory.HellingerCycle
