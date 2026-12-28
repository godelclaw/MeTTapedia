import Mettapedia.ProbabilityTheory.FlipInformation
import Mettapedia.ProbabilityTheory.ExponentialTiltEntropy
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The information cost of a small conditional logarithmic moment

Suppose each reading can have its sign reversed at bounded cost without changing
the other readings. At fixed report, a small exponential moment in either
direction predicts which tail will be rare. If both moments are large, charge
the symmetrized logarithmic moment. The result is a lower bound on mutual
information with an explicit tradeoff for every choice of threshold.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace Mettapedia.ProbabilityTheory.FlipInformation

variable {X W ι : Type*} [MeasurableSpace X] [MeasurableSpace W]

/-- The log moment of a scalar reading with its sign and scale in the source. -/
def logMoment (ν : Measure X) (f : X → ℝ) (u : ℝ) :=
  Real.log (∫ x, Real.exp (u * f x) ∂ν)

/-- The average of the two log moments is insensitive to additive constants. -/
def pressure (ν : Measure X) (f : X → ℝ) (u : ℝ) :=
  (logMoment ν f u + logMoment ν f (-u)) / 2

section Row

variable (ν : Measure X) [IsProbabilityMeasure ν] {f : X → ℝ}
    (hf : Measurable f) {K : ℝ} (hk : ∀ x, |f x| ≤ K)

include hf hk

private lemma exp_int (u : ℝ) : Integrable (fun x => Real.exp (u * f x)) ν := by
  refine Integrable.of_bound (measurable_const.mul hf).exp.aestronglyMeasurable
    (Real.exp (|u| * K)) (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (hk x) (abs_nonneg _)))

private lemma log_bounds (u : ℝ) :
    u * (∫ x, f x ∂ν) ≤ logMoment ν f u ∧ logMoment ν f u ≤ |u| * K := by
  have hi : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable K
    (.of_forall fun x => by simpa only [Real.norm_eq_abs] using hk x)
  have he := exp_int ν hf hk u
  constructor
  · rw [← integral_const_mul]
    exact ExponentialTiltEntropy.mean_le_log_integral_exp ν _ (hi.const_mul u) he
  · have h := integral_mono he (integrable_const (Real.exp (|u| * K))) (fun x =>
      Real.exp_le_exp.mpr ((le_abs_self (u * f x)).trans ((abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left (hk x) (abs_nonneg _)))))
    simpa only [logMoment, integral_const, probReal_univ, one_smul, Real.log_exp] using
      Real.log_le_log (integral_exp_pos he) h

lemma pressure_bounds (u : ℝ) :
    0 ≤ pressure ν f u ∧ pressure ν f u ≤ |u| * K := by
  have h := log_bounds ν hf hk u
  have h' := log_bounds ν hf hk (-u)
  rw [abs_neg] at h'
  unfold pressure
  constructor <;> linarith

private lemma source_tail {u r L : ℝ} (h : logMoment ν f u ≤ L) :
    ν.real {x | r ≤ u * f x} ≤ Real.exp (L - r) := by
  have he := exp_int ν hf hk u
  have hm : MeasurableSet {x | r ≤ u * f x} :=
    measurableSet_le measurable_const (measurable_const.mul hf)
  have hle : ν.real {x | r ≤ u * f x} * Real.exp r ≤ Real.exp L := by
    refine le_trans ?_ (Real.exp_le_exp.mpr h)
    rw [logMoment, Real.exp_log (integral_exp_pos he), ← smul_eq_mul, ← integral_indicator_const _ hm]
    apply integral_mono ((integrable_const _).indicator hm) he
    intro x
    by_cases hx : r ≤ u * f x
    · simp [Set.indicator, hx]
    · simp [Set.indicator, hx, (Real.exp_pos _).le]
  rwa [Real.exp_sub, le_div_iff₀ (Real.exp_pos r)]

end Row


private def direction (ν : Measure X) (f : X → ℝ) (u L : ℝ) : ℝ :=
  if logMoment ν f u ≤ L then -1 else if logMoment ν f (-u) ≤ L then 1 else 0

section Row

variable (ν : Measure X) [IsProbabilityMeasure ν] {f : X → ℝ}
    (hf : Measurable f) {K : ℝ} (hk : ∀ x, |f x| ≤ K)

include hf hk

private lemma active {u r L : ℝ} (hL : 0 < L) :
    ν.real {x | r ≤ |f x|} - pressure ν f u / L ≤
      ν.real {x | r ≤ |direction ν f u L * f x|} := by
  have hn := div_nonneg (pressure_bounds ν hf hk u).1 hL.le
  unfold direction
  split_ifs with h h'
  · simpa using sub_le_self (ν.real {x | r ≤ |f x|}) hn
  · simpa using sub_le_self (ν.real {x | r ≤ |f x|}) hn
  · have hh : 1 ≤ pressure ν f u / L := by
      rw [le_div_iff₀ hL]
      unfold pressure
      linarith
    have hu : ν.real {x | r ≤ |f x|} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    exact (sub_nonpos.mpr (hu.trans hh)).trans measureReal_nonneg

private lemma error {u r L : ℝ} (hu : 0 ≤ u) (hr : 0 < r) :
    ν.real {x | direction ν f u L * f x ≤ -r} ≤ Real.exp (L - u * r) := by
  unfold direction
  split_ifs with h h'
  · refine (measureReal_mono ?_).trans (source_tail ν hf hk h)
    intro x hx
    change -1 * f x ≤ -r at hx
    exact mul_le_mul_of_nonneg_left (show r ≤ f x by linarith) hu
  · refine (measureReal_mono ?_).trans (source_tail ν hf hk h')
    intro x hx
    change 1 * f x ≤ -r at hx
    change u * r ≤ -u * f x
    rw [neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith) hu
  · simpa [hr.not_ge] using (Real.exp_pos (L - u * r)).le

end Row

variable (μ : Measure W) [IsProbabilityMeasure μ] (κ : Kernel W X) [IsMarkovKernel κ]

omit [IsMarkovKernel κ] in
private lemma log_meas {f : X → ℝ} (hf : Measurable f) (u : ℝ) :
    Measurable fun w => logMoment (κ w) f u := by
  unfold logMoment
  exact ((measurable_const.mul hf).exp.stronglyMeasurable.integral_kernel.measurable).log

omit [IsMarkovKernel κ] in
private lemma direction_meas {f : X → ℝ} (hf : Measurable f) (u L : ℝ) :
    Measurable fun w => direction (κ w) f u L := by
  exact Measurable.ite (measurableSet_le (log_meas κ hf u) measurable_const)
    measurable_const (Measurable.ite (measurableSet_le (log_meas κ hf (-u)) measurable_const)
      measurable_const measurable_const)


private lemma slices {A : Set (W × X)} (ha : MeasurableSet A) :
    Integrable (fun w => (κ w).real {x | (w, x) ∈ A}) μ ∧
      (∫ w, (κ w).real {x | (w, x) ∈ A} ∂μ) = (μ ⊗ₘ κ).real A := by
  have hi : Integrable (A.indicator (1 : W × X → ℝ)) (μ ⊗ₘ κ) :=
    (integrable_const (1 : ℝ)).indicator ha
  have he (w : W) : (∫ x, A.indicator (1 : W × X → ℝ) (w,x) ∂κ w) =
      (κ w).real {x | (w,x) ∈ A} := by
    exact integral_indicator_one (μ := κ w) (measurable_prodMk_left ha)
  constructor
  · have hh := ((Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi).2
    have hn (z : W × X) : ‖A.indicator (1 : W × X → ℝ) z‖ =
        A.indicator (1 : W × X → ℝ) z :=
      Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) z)
    simp_rw [hn, he] at hh
    exact hh
  · simp_rw [← integral_indicator_one (μ := μ ⊗ₘ κ) ha, Measure.integral_compProd hi, he]

private lemma report_bound {f : X → ℝ} (hf : Measurable f) {K : ℝ} (hk : ∀ x, |f x| ≤ K)
    {u r L p : ℝ} (hu : 0 ≤ u) (hr : 0 < r) (hL : 0 < L) (hp : 0 ≤ p) :
    let a (w : W) := direction (κ w) f u L
    p / 2 * ((μ ⊗ₘ κ).snd.real {x | r ≤ |f x|} - (∫ w, pressure (κ w) f u ∂μ) / L) -
      Real.exp (L - u * r) ≤
    p / 2 * (μ ⊗ₘ κ).real {z | r ≤ |a z.1 * f z.2|} -
      (μ ⊗ₘ κ).real {z | a z.1 * f z.2 ≤ -r} := by
  intro a
  have hm : Measurable fun z : W × X => a z.1 * f z.2 :=
    ((direction_meas κ hf u L).comp measurable_fst).mul (hf.comp measurable_snd)
  have he := slices μ κ (measurableSet_le hm (measurable_const (a := -r)))
  have ha := slices μ κ (measurableSet_le (measurable_const (a := r)) hm.norm)
  have hs := slices μ κ (measurableSet_le (measurable_const (a := r))
    ((hf.comp (measurable_snd (α := W))).norm))
  simp only [Function.comp_apply, Real.norm_eq_abs] at ha hs
  have hi : Integrable (fun w => pressure (κ w) f u) μ := by
    refine Integrable.of_bound (((log_meas κ hf u).add
      (log_meas κ hf (-u))).div_const 2).aestronglyMeasurable (|u| * K) ?_
    filter_upwards with w
    change ‖pressure (κ w) f u‖ ≤ _
    have hh := pressure_bounds (κ w) hf hk u
    rw [Real.norm_of_nonneg hh.1]
    exact hh.2
  have hh : (μ ⊗ₘ κ).snd.real {x | r ≤ |f x|} =
      (μ ⊗ₘ κ).real {z | r ≤ |f z.2|} := by
    rw [Measure.real_def, Measure.snd_apply]
    · rfl
    · simpa only [Real.norm_eq_abs] using measurableSet_le
        (measurable_const (a := r)) hf.norm
  apply sub_le_sub
  · apply mul_le_mul_of_nonneg_left _ (div_nonneg hp (by norm_num))
    rw [hh, ← hs.2, ← ha.2, ← integral_div, ← integral_sub hs.1 (hi.div_const _)]
    exact integral_mono (hs.1.sub (hi.div_const L)) ha.1
      (fun w => active (κ w) hf hk hL)
  · rw [← he.2]
    simpa using integral_mono he.1 (integrable_const (Real.exp (L - u * r)))
      (fun w => error (κ w) hf hk hu hr)


/-- Conditional pressure or mutual information is large. The report law is μ,
the conditional law of the readings is κ, and the density ratio is needed only
for their unconditional marginal. The scales and costs may differ by test. -/
theorem information (s : Finset ι) (read : ι → X → ℝ) (r R p u L : ι → ℝ) (τ : ι → X → X)
    (hx : ∀ i, Measurable (read i)) (hk : ∀ i, ∃ k, ∀ x, |read i x| ≤ k)
    (hcut : ∀ i, 0 < r i) (hu : ∀ i, 0 ≤ u i) (hL : ∀ i, 0 < L i)
    (hm : ∀ i, Measurable (τ i))
    (hneg : ∀ i x, read i (τ i x) = -read i x)
    (hfix : ∀ i j, j ≠ i → ∀ x, read j (τ i x) = read j x)
    (hr : ∀ i, 0 ≤ R i) (hp : ∀ i, 0 ≤ p i) (hpr : ∀ i, p i * (1 + R i) ≤ 1)
    (hmap : ∀ i, (μ ⊗ₘ κ).snd.map (τ i) ≤ ENNReal.ofReal (R i) • (μ ⊗ₘ κ).snd) :
    ENNReal.ofReal (∑ i ∈ s, (p i / 2 * ((μ ⊗ₘ κ).snd.real {x | r i ≤ |read i x|} -
        (∫ w, pressure (κ w) (read i) (u i) ∂μ) / L i) - Real.exp (L i - u i * r i))) ≤
      klDiv (μ ⊗ₘ κ) (μ.prod (μ ⊗ₘ κ).snd) := by
  let a i w := direction (κ w) (read i) (u i) (L i)
  have h := report (μ ⊗ₘ κ) s read a r R p τ hx
    (fun i => direction_meas κ (hx i) (u i) (L i)) hm hneg hfix hr hp hpr hmap
  rw [Measure.fst_compProd] at h
  refine le_trans (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum ?_)) h
  intro i _
  obtain ⟨_, hb⟩ := hk i
  exact report_bound μ κ (hx i) hb (hu i) (hcut i) (hL i) (hp i)

end Mettapedia.ProbabilityTheory.FlipInformation
