import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pairwise comparison for successive statistical experiments

Bound the squared separation of two expectations by the sum of their
second moments. For densities this is a bound on triangular discrimination.
In a chain, center the intermediate prediction at the mean under the two
input rows taken with equal weights. Keeping the cross term improves the
composition constant, with no reference measure or dimension restriction.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace Mettapedia.ProbabilityTheory.ChannelComparison

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Comparison for all bounded real observations. -/
def Bound (P : Kernel X Y) (d : ℝ) : Prop :=
  ∀ (f : Y → ℝ), Measurable f → (∃ C, ∀ y, |f y| ≤ C) → ∀ x x',
    ((∫ y, f y ∂P x) - ∫ y, f y ∂P x')^2 ≤
      d * ((∫ y, f y ^ 2 ∂P x) + ∫ y, f y ^ 2 ∂P x')

section Tests

variable {μ ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f w : Y → ℝ} {a : ℝ}

private lemma intSq (hf : Measurable f) (hb : ∃ C, ∀ y, |f y| ≤ C) :
    Integrable f μ ∧ Integrable (fun y ↦ f y ^ 2) μ := by
  obtain ⟨C,hC⟩ := hb
  refine ⟨Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun y ↦ ?_), Integrable.of_bound
      (hf.pow_const 2).aestronglyMeasurable (C^2) (Filter.Eventually.of_forall fun y ↦ ?_)⟩
  · exact (Real.norm_eq_abs _).trans_le (hC y)
  · rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC y) _

private lemma center (hf : Integrable f μ) (hs : Integrable (fun y ↦ f y ^ 2) μ)
    (c : ℝ) :
    (∫ y, (f y - c)^2 ∂μ) =
      (∫ y, f y ^ 2 ∂μ) - 2*c*(∫ y, f y ∂μ) + c^2 := by
  have H (y) : (f y - c)^2 = f y ^ 2 - 2*c*f y + c^2 := by ring
  simp_rw [H]
  rw [integral_add (f := fun y ↦ f y ^ 2 - 2*c*f y) (hs.sub (hf.const_mul (2*c))) (integrable_const _),
    integral_sub hs (hf.const_mul (2*c)), integral_const_mul]
  simp

/-- Integrate a pairwise comparison against two arbitrary input laws. -/
theorem cross (hf : Integrable f μ) (hs : Integrable (fun y ↦ f y ^ 2) μ)
    (hw : Integrable w μ)
    (hf' : Integrable f ν) (hs' : Integrable (fun y ↦ f y ^ 2) ν)
    (hw' : Integrable w ν)
    (h : ∀ y z, (f y - f z)^2 ≤ a * (w y + w z)) :
    (∫ y, f y ^ 2 ∂μ) - 2*(∫ y, f y ∂μ)*(∫ y, f y ∂ν) + (∫ y, f y ^ 2 ∂ν) ≤
      a * ((∫ y, w y ∂μ) + ∫ y, w y ∂ν) := by
  let m := ∫ y, f y ∂μ
  let s := ∫ y, f y ^ 2 ∂μ
  let t := ∫ y, w y ∂μ
  have hh (z) : s - 2*m*f z + f z ^ 2 ≤ a * (t + w z) := by
    have H := integral_mono
      ((hs.sub (hf.const_mul (2*f z))).add (integrable_const (μ := μ) (f z ^ 2)))
      ((hw.add (integrable_const (w z))).const_mul a)
      (fun y ↦ show f y ^ 2 - 2*f z*f y + f z ^ 2 ≤ a * (w y + w z) by
        linarith only [h y z])
    simp only [Pi.add_apply,Pi.sub_apply] at H
    rw [integral_add (f := fun y ↦ f y ^ 2 - 2*f z*f y) (hs.sub (hf.const_mul (2*f z))) (integrable_const _),
      integral_sub hs (hf.const_mul (2*f z)), integral_const_mul, integral_const_mul,
      integral_add hw (integrable_const _)] at H
    simp only [integral_const,probReal_univ,one_smul] at H
    unfold m s t
    linarith
  have H := integral_mono
    (((integrable_const s).sub (hf'.const_mul (2*m))).add hs')
    (((integrable_const t).add hw').const_mul a) hh
  simp only [Pi.add_apply,Pi.sub_apply] at H
  rw [integral_add (f := fun y ↦ s - 2*m*f y) ((integrable_const s).sub (hf'.const_mul (2*m))) hs',
    integral_sub (integrable_const s) (hf'.const_mul (2*m)), integral_const_mul,
    integral_const_mul, integral_add (integrable_const t) hw'] at H
  simpa only [integral_const,probReal_univ,one_smul] using H

end Tests

variable {P : Kernel X Y} {Q : Kernel Y Z} [IsMarkovKernel P] [IsMarkovKernel Q]
    {a b : ℝ}

private lemma pull {f : Z → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ z, |f z| ≤ C) :
    Measurable (fun y ↦ ∫ z, f z ∂Q y) ∧ ∀ y, |∫ z, f z ∂Q y| ≤ C := by
  refine ⟨hf.stronglyMeasurable.integral_kernel.measurable, fun y ↦ ?_⟩
  have H := norm_integral_le_of_norm_le_const (μ := Q y)
    (Filter.Eventually.of_forall fun z ↦ (Real.norm_eq_abs (f z)).trans_le (hb z))
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using H

/-- Keeping the difference of the two means in the cross term gives a
strict improvement on the product comparison when both bounds are positive. -/
theorem Bound.comp (hP : Bound P a) (hQ : Bound Q b) (ha : 0 ≤ a) :
    Bound (Q ∘ₖ P) (a * b / (1 + a / 2)) := by
  rintro f hf ⟨C,hb⟩ x x'
  let g := fun y ↦ ∫ z, f z ∂Q y
  let w := fun y ↦ ∫ z, f z ^ 2 ∂Q y
  have ⟨gm,gb⟩ : Measurable g ∧ ∀ y, |g y| ≤ C := pull hf hb
  have ⟨wm,wb⟩ : Measurable w ∧ ∀ y, |w y| ≤ C^2 :=
    pull (hf.pow_const 2) fun z ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb z) _
  have gI (v : X) := intSq (μ := P v) gm ⟨C,gb⟩
  have wI (v : X) := (intSq (μ := P v) wm ⟨C^2,wb⟩).1
  have H := cross (gI x).1 (gI x).2 (wI x) (gI x').1 (gI x').2 (wI x')
    (hQ f hf ⟨C,hb⟩)
  let c := ((∫ y, g y ∂P x) + ∫ y, g y ∂P x') / 2
  have G := hP (fun y ↦ g y - c) (gm.sub measurable_const)
    ⟨C + |c|,fun y ↦ (abs_sub _ _).trans (add_le_add_left (gb y) _)⟩ x x'
  rw [integral_sub (gI x).1 (integrable_const _),
    integral_sub (gI x').1 (integrable_const _), center (gI x).1 (gI x).2,
    center (gI x').1 (gI x').2] at G
  simp only [integral_const,probReal_univ,one_smul,c] at G
  have fI (v : X) := intSq (μ := (Q ∘ₖ P) v) hf ⟨C,hb⟩
  rw [Kernel.integral_comp (fI x).1, Kernel.integral_comp (fI x').1,
    Kernel.integral_comp (fI x).2, Kernel.integral_comp (fI x').2]
  change ((∫ y, g y ∂P x) - ∫ y, g y ∂P x')^2 ≤
    a * b / (1 + a / 2) * ((∫ y, w y ∂P x) + ∫ y, w y ∂P x')
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 1 + a/2)]
  linarith only [G,mul_le_mul_of_nonneg_left H ha]

/-- Average a family of pair comparisons over a coupling. The costs can
depend on the pair, or on all the variables used to sample the pair. -/
theorem mixture {μ : Measure X} {u p w : X → ℝ} (hu : Integrable u μ)
    (hp : Integrable p μ) (hw : Integrable w μ)
    (h : ∀ᵐ x ∂μ, 0 ≤ p x ∧ 0 ≤ w x ∧ u x ^ 2 ≤ p x * w x) :
    (∫ x, u x ∂μ)^2 ≤ (∫ x, p x ∂μ) * ∫ x, w x ∂μ := by
  have H (t : ℝ) : 0 ≤ (∫ x, p x ∂μ) * (t*t) + (2*(∫ x, u x ∂μ))*t + ∫ x, w x ∂μ := by
    have H₀ : 0 ≤ ∫ x, p x * (t*t) + 2*u x*t + w x ∂μ := by
      apply integral_nonneg_of_ae
      filter_upwards [h] with x hx
      obtain ⟨hp',hw',h'⟩ := hx
      have hh : -(2*u x*t) ≤ p x * (t*t) + w x := by
        apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg hp' (mul_self_nonneg _)) hw')
        nlinarith only [mul_le_mul_of_nonneg_right h' (sq_nonneg t),
          sq_nonneg (p x * (t*t) - w x)]
      change 0 ≤ p x * (t*t) + 2*u x*t + w x
      linarith only [hh]
    have hi : Integrable (fun x ↦ p x * (t*t) + 2*u x*t) μ :=
      (hp.mul_const _).add ((hu.const_mul _).mul_const _)
    rw [integral_add hi hw,integral_add (hp.mul_const _) ((hu.const_mul _).mul_const _),
      integral_mul_const, integral_mul_const, integral_const_mul] at H₀
    exact H₀
  have H' := discrim_le_zero H
  unfold discrim at H'
  linarith

/-- A centered score on the intermediate law acts on the final experiment
with the same comparison constant, irrespective of how that law arose. -/
theorem Bound.score (hQ : Bound Q b) {μ : Measure Y} [IsProbabilityMeasure μ]
    {s : Y → ℝ} (hs : Integrable s μ) (hs₂ : Integrable (fun y ↦ s y ^ 2) μ)
    (h0 : ∫ y, s y ∂μ = 0)
    {f : Z → ℝ} (hf : Measurable f) (hB : ∃ C, ∀ z, |f z| ≤ C) :
    (∫ y, s y * (∫ z, f z ∂Q y) ∂μ)^2 ≤
      (∫ y, s y ^ 2 ∂μ) * (b * ∫ y, ∫ z, f z ^ 2 ∂Q y ∂μ) := by
  obtain ⟨C,hb⟩ := hB
  let g := fun y ↦ ∫ z, f z ∂Q y
  let w := fun y ↦ ∫ z, f z ^ 2 ∂Q y
  have ⟨gm,gb⟩ : Measurable g ∧ ∀ y, |g y| ≤ C := pull hf hb
  have ⟨wm,wb⟩ : Measurable w ∧ ∀ y, |w y| ≤ C^2 :=
    pull (hf.pow_const 2) fun z ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb z) _
  have ⟨gI,g₂⟩ := intSq (μ := μ) gm ⟨C,gb⟩
  have wI := (intSq (μ := μ) wm ⟨C^2,wb⟩).1
  let c := ∫ y, g y ∂μ
  have hc : (∫ y, (g y - c)^2 ∂μ) ≤ b * ∫ y, w y ∂μ := by
    rw [center gI g₂]
    unfold c
    linarith only [cross gI g₂ wI gI g₂ wI (hQ f hf ⟨C,hb⟩)]
  have hu : Integrable (fun y ↦ s y * g y) μ :=
    hs.mul_bdd gm.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦
      (Real.norm_eq_abs _).trans_le (gb y))
  have hi : Integrable (fun y ↦ (g y - c)^2) μ :=
    (intSq (gm.sub measurable_const) ⟨C + |c|,fun y ↦
      (abs_sub _ _).trans (add_le_add_left (gb y) _)⟩).2
  have H := mixture (hu.sub (hs.mul_const c)) hs₂ hi
    (Filter.Eventually.of_forall fun y ↦ ⟨sq_nonneg _,sq_nonneg _,
      le_of_eq (show (s y * g y - s y * c)^2 = s y^2 * (g y - c)^2 by ring)⟩)
  simp only [Pi.sub_apply] at H
  rw [integral_sub hu (hs.mul_const c),integral_mul_const,h0,zero_mul,sub_zero] at H
  exact H.trans (mul_le_mul_of_nonneg_left hc (integral_nonneg fun _ ↦ sq_nonneg _))

end Mettapedia.ProbabilityTheory.ChannelComparison
