import Mettapedia.ProbabilityTheory.FiniteExponentialSources
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Exceptional insertions at different thresholds

A family of nonnegative costs can vanish below prescribed individual
thresholds. A moment estimate on arbitrary subfamilies then gives an
exponentially small log price at half strength. The same saving applies
to products of complex insertions after conditioning on any retained data.
All costs may depend on the same variables.
-/

set_option autoImplicit false
noncomputable section

open Finset MeasureTheory
open scoped Classical

namespace Mettapedia.ProbabilityTheory.FiniteExponentialSources

variable {ι Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  {s : Finset ι} {f : ι → Ω → ℝ} {a h : ι → ℝ}

/-- The hypothesis uses the full joint law, including for the empty set. -/
structure Threshold (μ : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ) (a h : ι → ℝ) : Prop where
  measurable : ∀ i, Measurable (f i)
  gap : ∀ i ∈ s, ∀ x, f i x = 0 ∨ a i ≤ f i x
  finite : ∀ t ⊆ s, Integrable (fun x => Real.exp (∑ i ∈ t, 2 * f i x)) μ
  source : ∀ t ⊆ s, (∫ x, Real.exp (∑ i ∈ t, 2 * f i x) ∂μ) ≤ Real.exp (∑ i ∈ t, h i)

namespace Threshold

variable (H : Threshold μ s f a h)

private def major (f : ι → Ω → ℝ) (a : ι → ℝ) (i : ι) (x : Ω) : ℝ :=
  Real.exp (2 * f i x - a i)

omit mΩ in
private lemma major_prod (t : Finset ι) (x : Ω) :
    (∏ i ∈ t, major f a i x) =
      Real.exp (-(∑ i ∈ t, a i)) * Real.exp (∑ i ∈ t, 2 * f i x) := by
  unfold major
  rw [← Real.exp_sum, sum_sub_distrib, ← Real.exp_add, sub_eq_add_neg, add_comm]

include H

private lemma major_finite (t : Finset ι) (ht : t ⊆ s) :
    Integrable (fun x => ∏ i ∈ t, major f a i x) μ := by
  simp_rw [major_prod]
  exact (H.finite t ht).const_mul _

private lemma major_bound (t : Finset ι) (ht : t ⊆ s) :
    (∫ x, ∏ i ∈ t, major f a i x ∂μ) ≤ ∏ i ∈ t, Real.exp (h i - a i) := by
  simp_rw [major_prod]
  rw [integral_const_mul, ← Real.exp_sum, sum_sub_distrib, Real.exp_sub, Real.exp_neg]
  simpa only [div_eq_mul_inv, mul_comm] using
    mul_le_mul_of_nonneg_left (H.source t ht) (inv_nonneg.mpr (Real.exp_pos (∑ i ∈ t,a i)).le)

lemma pressure (u : Finset ι) (hu : u ⊆ s) :
    Integrable (fun x => Real.exp (∑ i ∈ u, f i x)) μ ∧
    (∫ x, Real.exp (∑ i ∈ u, f i x) ∂μ) ≤ Real.exp (∑ i ∈ u, Real.exp (h i - a i)) := by
  have hp (x : Ω) : Real.exp (∑ i ∈ u, f i x) ≤
      ∑ t ∈ u.powerset, ∏ i ∈ t, major f a i x := by
    rw [Real.exp_sum, ← prod_one_add]
    refine prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i hi => ?_
    unfold major
    rcases H.gap i (hu hi) x with h0|hx
    · rw [h0, Real.exp_zero]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · refine le_trans (Real.exp_le_exp.mpr ?_) (le_add_of_nonneg_left zero_le_one)
      linarith
  have hfin := fun t (ht : t ∈ u.powerset) => H.major_finite t ((mem_powerset.mp ht).trans hu)
  have he := integrable_finsetSum _ hfin
  have hm : Measurable (fun x => Real.exp (∑ i ∈ u, f i x)) :=
    (Finset.measurable_fun_sum u fun i _ => H.measurable i).exp
  have hi := he.mono' hm.aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hp x)
  refine ⟨hi, (integral_mono hi he hp).trans ?_⟩
  rw [integral_finsetSum _ hfin]
  refine (sum_le_sum fun t ht => H.major_bound t ((mem_powerset.mp ht).trans hu)).trans ?_
  rw [← prod_one_add, Real.exp_sum]
  exact prod_le_prod₀ (fun i _ => by positivity) fun i _ => by
    rw [add_comm]
    exact Real.add_one_le_exp _

theorem fractional {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1) :
    Integrable (fun x => Real.exp (∑ i ∈ s, w i * f i x)) μ ∧
    (∫ x, Real.exp (∑ i ∈ s, w i * f i x) ∂μ) ≤
      Real.exp (∑ i ∈ s, w i * Real.exp (h i - a i)) :=
  fractional_source μ s f (fun i => Real.exp (h i - a i)) w H.measurable hw hw'
    (fun t ht => (H.pressure t (mem_powerset.mp ht)).1)
    (fun t ht => (H.pressure t (mem_powerset.mp ht)).2)

/-- Conditional moments of a signed or complex product, keeping the
actual marginal. Different insertions can have different amplitudes,
and the conditioning data can overlap all of them. -/
theorem posterior (hm : m ≤ mΩ)
    (u : Finset ι) (hu : u ⊆ s) {r : ℝ} (hr : 1 ≤ r)
    (G : ι → Ω → ℂ) (A : ι → ℝ)
    (hmG : ∀ i ∈ u, Measurable (G i)) (hA : ∀ i ∈ u, 0 ≤ A i)
    (hG : ∀ i ∈ u, ∀ x, G i x ≠ 0 → f i x ≠ 0 ∧
        ‖G i x‖ ≤ A i * Real.exp (f i x / r)) :
    let F (x : Ω) := ∏ i ∈ u, G i x
    Integrable F μ ∧ Integrable (fun x => ‖μ[F|m] x‖ ^ r) μ ∧
    (∫ x, ‖μ[F|m] x‖ ^ r ∂μ) ≤ ∏ i ∈ u, (A i ^ r * Real.exp (h i - a i)) := by
  let F (x : Ω) := ∏ i ∈ u, G i x
  have hr' : 0 < r := by linarith
  have hmF : Measurable F := measurable_fun_prod u hmG
  have bp (x : Ω) : ‖F x‖ ^ r ≤
      (∏ i ∈ u, A i ^ r) * ∏ i ∈ u, major f a i x := by
    unfold F
    rw [norm_prod, ← Real.finsetProd_rpow _ _ (fun i _ => norm_nonneg _), ← prod_mul_distrib]
    refine prod_le_prod₀ (fun i _ => by positivity) fun i hi => ?_
    have hai := hA i hi
    unfold major
    by_cases hz : G i x = 0
    · rw [hz, norm_zero, Real.zero_rpow hr'.ne']
      positivity
    obtain ⟨hne,hb⟩ := hG i hi x hz
    have hg := (H.gap i (hu hi) x).resolve_left hne
    refine (Real.rpow_le_rpow (norm_nonneg _) hb hr'.le).trans ?_
    rw [Real.mul_rpow hai (Real.exp_pos _).le, ← Real.exp_mul, div_mul_cancel₀ _ hr'.ne']
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have he := (H.major_finite u hu).const_mul (∏ i ∈ u, A i ^ r)
  have hi : Integrable (fun x => ‖F x‖ ^ r) μ :=
    he.mono' (hmF.norm.pow_const r).aestronglyMeasurable (.of_forall fun x => by
      exact (Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r)).le.trans (bp x))
  have hone : Integrable (fun _ : Ω => (1 : ℝ)) μ := by
    simpa using H.finite ∅ (empty_subset _)
  have hf : Integrable F μ := by
    refine (hone.add hi).mono' hmF.aestronglyMeasurable (.of_forall fun x => ?_)
    change ‖F x‖ ≤ 1 + ‖F x‖ ^ r
    rcases le_total ‖F x‖ 1 with hle|hge
    · exact hle.trans (le_add_of_nonneg_right (by positivity))
    · exact (Real.self_le_rpow_of_one_le hge hr).trans (le_add_of_nonneg_left zero_le_one)
  have hci : Integrable (fun x => ‖μ[F|m] x‖ ^ r) μ := by
    have hj : Integrable (μ[fun x => ‖F x‖ ^ r | m]) μ := integrable_condExp
    refine hj.mono' ?_ ?_
    · exact ((stronglyMeasurable_condExp.mono hm).measurable.norm.pow_const r).aestronglyMeasurable
    · filter_upwards [Integrable.norm_condExp_rpow_le (m := m) hr hi] with x hx
      exact (Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r)).le.trans hx
  refine ⟨hf, hci, (integral_norm_condExp_rpow_le hr hi).trans ((integral_mono hi he bp).trans ?_)⟩
  rw [integral_const_mul, prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left (H.major_bound u hu)
    (prod_nonneg fun i hi => Real.rpow_nonneg (hA i hi) r)

end Threshold

end Mettapedia.ProbabilityTheory.FiniteExponentialSources
