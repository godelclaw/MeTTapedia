/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonRegionalMinimum
import Mettapedia.QuantumTheory.YangMills.WilsonKineticWindingFlat
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedMarginalCurvature
import Mettapedia.ProbabilityTheory.CompactGibbsPolynomialMoments
import Mettapedia.ProbabilityTheory.ConditionalMoments

/-!
# Matched Wilson collar normalization

A comparison of weights on a set of positive actual probability controls
the full regional partition. For a Wilson collar the reference uses the
same kernel and source. Their common trial quotient keeps the generated
incoming prior and its kinetic baseline. The quotient is an explicit
exterior factor in the exact good/bad density identity.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open scoped Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonMatchedCollar

open WilsonBlockElimination

section Comparison

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- A common trial at a specified exterior fixes the matching factor. -/
def matchedPartition (A R : C(X, ℝ)) (u₀ : X) : ℝ :=
  (∫ x, R x ∂μ) * (A u₀ / R u₀)

lemma matchedPartition_pos (A R : C(X, ℝ)) (hA : ∀ x, 0 < A x)
    (hR : ∀ x, 0 < R x) (u₀ : X) : 0 < matchedPartition μ A R u₀ :=
  mul_pos (partition_pos μ R hR) (div_pos (hA u₀) (hR u₀))

/-- The local mask is carried with its full density. The complement is
normalized by precisely the same exterior factor and reference partition. -/
def matchedDensity (A R : C(X, ℝ)) (u₀ : X) (B : C(X, ℝ)) : C(X, ℝ) :=
  ⟨fun u => A u * B u / matchedPartition μ A R u₀,
    (A.continuous.mul B.continuous).div_const _⟩

theorem matchedDensity_split (A R : C(X, ℝ)) (hA : ∀ x, 0 < A x)
    (hR : ∀ x, 0 < R x) (u₀ : X) (B : C(X, ℝ)) (u : X) :
    matchedPartition μ A R u₀ *
      (matchedDensity μ A R u₀ B u + matchedDensity μ A R u₀ (1 - B) u) = A u := by
  have hz := (matchedPartition_pos μ A R hA hR u₀).ne'
  simp only [matchedDensity, ContinuousMap.coe_mk, ContinuousMap.sub_apply,
    ContinuousMap.one_apply]
  field_simp [hz]
  ring

private theorem partition_le_of_weight_le_on (A R : C(X, ℝ)) (hR : ∀ x, 0 ≤ R x)
    (E : Set X) (hE : MeasurableSet E)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hprob : c * (∫ x, A x ∂μ) ≤ ∫ x in E, A x ∂μ)
    (hweight : ∀ x ∈ E, A x ≤ C * R x) :
    (∫ x, A x ∂μ) ≤ (C / c) * (∫ x, R x ∂μ) := by
  have hIA := CompactTransferGap.IntegralKernel.integrable_continuous_fun μ A.continuous
  have hIR := CompactTransferGap.IntegralKernel.integrable_continuous_fun μ
    (R.continuous.const_mul C)
  have h := hprob.trans ((setIntegral_mono_on hIA.integrableOn hIR.integrableOn hE hweight).trans
    (setIntegral_le_integral hIR (Filter.Eventually.of_forall (fun x => mul_nonneg hC (hR x)))))
  rw [integral_const_mul] at h
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hc).mpr
  rwa [mul_comm]

/-- Positive actual mass on a common comparison set bounds the full
partition ratio, with an explicit charge of the reciprocal of that mass. -/
theorem partition_le_of_common_event (A R : C(X, ℝ)) (hA : ∀ x, 0 < A x)
    (hR : ∀ x, 0 < R x) (u₀ : X) (E : Set X) (hE : MeasurableSet E)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hprob : c * (∫ x, A x ∂μ) ≤ ∫ x in E, A x ∂μ)
    (hweight : ∀ x ∈ E, A x ≤ C * (A u₀ / R u₀) * R x) :
    (∫ x, A x ∂μ) ≤ (C / c) * matchedPartition μ A R u₀ := by
  have h := partition_le_of_weight_le_on μ A R (fun x => (hR x).le) E hE hc
    (mul_nonneg hC (div_pos (hA u₀) (hR u₀)).le) hprob hweight
  convert h using 1
  unfold matchedPartition
  ring

private theorem matched_ratio_ge_of_conditioned_defect (A R : C(X, ℝ))
    (hA : ∀ x, 0 < A x) (hR : ∀ x, 0 < R x) (u₀ : X)
    (E : Set X) (hE : MeasurableSet E) {p B : ℝ} (hp : 0 < p)
    (hcap : p ≤ (normalizedLaw μ R).real E)
    (hmean : (∫ x, |Real.log (A x / R x) - Real.log (A u₀ / R u₀)|
        ∂_root_.ProbabilityTheory.cond (normalizedLaw μ R) E) ≤ B) :
    p * Real.exp (-B) ≤ (∫ x, A x ∂μ) / matchedPartition μ A R u₀ := by
  let ν := normalizedLaw μ R
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_normalizedLaw μ R hR
  let νE := _root_.ProbabilityTheory.cond ν E
  have hpos : 0 < ν.real E := hp.trans_le hcap
  let _ : IsProbabilityMeasure νE :=
    _root_.ProbabilityTheory.cond_isProbabilityMeasure (ENNReal.toReal_pos_iff.mp hpos).1.ne'
  let G : C(X, ℝ) := ⟨fun x => Real.log (A x / R x) - Real.log (A u₀ / R u₀),
    ((A.continuous.div R.continuous (fun x => (hR x).ne')).log
      (fun x => (div_pos (hA x) (hR x)).ne')).sub continuous_const⟩
  let F : C(X, ℝ) := ⟨fun x => Real.exp (G x), G.continuous.rexp⟩
  have hI : Integrable G νE := CompactTransferGap.IntegralKernel.integrable_continuous_fun νE G.continuous
  have hF : Integrable F νE := CompactTransferGap.IntegralKernel.integrable_continuous_fun νE F.continuous
  have hJ : Real.exp (∫ x, G x ∂νE) ≤ ∫ x, F x ∂νE :=
    convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall (fun _ => Set.mem_univ _)) hI hF
  have hB : -B ≤ ∫ x, G x ∂νE := by
    rw [neg_le, ← integral_neg]
    refine (integral_mono hI.neg
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun νE G.continuous.abs)
      (fun x => neg_le_abs (G x))).trans ?_
    exact hmean
  have hFx (x : X) : R x * F x = (A u₀ / R u₀)⁻¹ * A x := by
    change R x * Real.exp (Real.log (A x / R x) - Real.log (A u₀ / R u₀)) = _
    rw [Real.exp_sub, Real.exp_log (div_pos (hA x) (hR x)), Real.exp_log (div_pos (hA u₀) (hR u₀))]
    field_simp [(hR x).ne', (hR u₀).ne', (hA u₀).ne']
  calc
    _ ≤ ν.real E * (∫ x, F x ∂νE) :=
      mul_le_mul hcap ((Real.exp_le_exp.mpr hB).trans hJ) (Real.exp_nonneg _) hpos.le
    _ = ∫ x in E, F x ∂ν :=
      Mettapedia.ProbabilityTheory.ConditionalMoments.integral_cond_mul hE F
    _ ≤ ∫ x, F x ∂ν := setIntegral_le_integral
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun ν F.continuous)
      (Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _))
    _ = _ := by
      rw [integral_normalizedLaw μ R hR F, expectation, matchedPartition]
      simp_rw [hFx]
      rw [integral_const_mul]
      ring

/-- A guard of positive mass under each normalized weight and a bound on
the conditional absolute defect give a two-sided matched partition price.
The original unconditioned partitions and the literal trial quotient are
used in the conclusion. -/
theorem matched_log_ratio_abs_le_of_conditioned_defect (A R : C(X, ℝ))
    (hA : ∀ x, 0 < A x) (hR : ∀ x, 0 < R x) (u₀ : X)
    (E : Set X) (hE : MeasurableSet E) {p B : ℝ} (hp : 0 < p)
    (hcapA : p ≤ (normalizedLaw μ A).real E) (hcapR : p ≤ (normalizedLaw μ R).real E)
    (hmeanA : (∫ x, |Real.log (A x / R x) - Real.log (A u₀ / R u₀)|
        ∂_root_.ProbabilityTheory.cond (normalizedLaw μ A) E) ≤ B)
    (hmeanR : (∫ x, |Real.log (A x / R x) - Real.log (A u₀ / R u₀)|
        ∂_root_.ProbabilityTheory.cond (normalizedLaw μ R) E) ≤ B) :
    |Real.log ((∫ x, A x ∂μ) / matchedPartition μ A R u₀)| ≤ B - Real.log p := by
  have hflip (x : X) : Real.log (R x / A x) - Real.log (R u₀ / A u₀) =
      -(Real.log (A x / R x) - Real.log (A u₀ / R u₀)) := by
    rw [Real.log_div (hR x).ne' (hA x).ne', Real.log_div (hR u₀).ne' (hA u₀).ne',
      Real.log_div (hA x).ne' (hR x).ne', Real.log_div (hA u₀).ne' (hR u₀).ne']
    ring
  have hmeanA' : (∫ x, |Real.log (R x / A x) - Real.log (R u₀ / A u₀)|
      ∂_root_.ProbabilityTheory.cond (normalizedLaw μ A) E) ≤ B := by
    simpa only [hflip, abs_neg] using hmeanA
  have hAR := matched_ratio_ge_of_conditioned_defect μ A R hA hR u₀ E hE hp hcapR hmeanR
  have hRA := matched_ratio_ge_of_conditioned_defect μ R A hR hA u₀ E hE hp hcapA hmeanA'
  have hlogAR := Real.log_le_log (mul_pos hp (Real.exp_pos _)) hAR
  have hlogRA := Real.log_le_log (mul_pos hp (Real.exp_pos _)) hRA
  have hswap : ((∫ x, R x ∂μ) / matchedPartition μ R A u₀) =
      ((∫ x, A x ∂μ) / matchedPartition μ A R u₀)⁻¹ := by
    unfold matchedPartition
    field_simp [(partition_pos μ A hA).ne', (partition_pos μ R hR).ne', (hA u₀).ne', (hR u₀).ne']
  rw [hswap, Real.log_inv] at hlogRA
  rw [Real.log_mul hp.ne' (Real.exp_ne_zero _), Real.log_exp] at hlogAR hlogRA
  exact abs_le.mpr ⟨by linarith only [hlogAR], by linarith only [hlogRA]⟩

theorem integral_matchedDensity_eq (A R : C(X, ℝ)) (hA : ∀ x, 0 < A x)
    (u₀ : X) (B : C(X, ℝ)) :
    (∫ x, matchedDensity μ A R u₀ B x ∂μ) =
      ((∫ x, A x ∂μ) / matchedPartition μ A R u₀) * expectation μ A B := by
  simp only [matchedDensity, ContinuousMap.coe_mk, expectation, integral_div]
  have h := (partition_pos μ A hA).ne'
  by_cases hz : matchedPartition μ A R u₀ = 0
  · simp [hz]
  · field_simp [h, hz]

/-- Separate the full-law masked probability from the matched absolute
activity integral, with the latter retaining its specified denominator. -/
theorem integral_matchedDensity_le (A R : C(X, ℝ)) (hA : ∀ x, 0 < A x)
    (hR : ∀ x, 0 < R x) (u₀ : X) (B : C(X, ℝ)) (hB : ∀ x, 0 ≤ B x)
    (E : Set X) (hE : MeasurableSet E) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hprob : c * (∫ x, A x ∂μ) ≤ ∫ x in E, A x ∂μ)
    (hweight : ∀ x ∈ E, A x ≤ C * (A u₀ / R u₀) * R x) :
    (∫ x, matchedDensity μ A R u₀ B x ∂μ) ≤ (C / c) * expectation μ A B := by
  rw [integral_matchedDensity_eq μ A R hA u₀ B]
  have h := partition_le_of_common_event μ A R hA hR u₀ E hE hc hC hprob hweight
  have hBμ : 0 ≤ expectation μ A B := by
    unfold expectation
    exact div_nonneg (integral_nonneg (fun x => mul_nonneg (hA x).le (hB x)))
      (partition_pos μ A hA).le
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀
    (matchedPartition_pos μ A R hA hR u₀)).mpr h) hBμ

/-- The reference when a trial replaces some coordinates and leaves the
others as arguments. The matching factor varies with those arguments. -/
def trialMatchedWeight (A R : C(X, ℝ)) (hR : ∀ x, 0 < R x) (trial : C(X, X)) :
    C(X, ℝ) :=
  ⟨fun x => (A (trial x) / R (trial x)) * R x,
    (((A.continuous.comp trial.continuous).div (R.continuous.comp trial.continuous)
      (fun x => (hR (trial x)).ne')).mul R.continuous)⟩

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma trialMatchedWeight_pos (A R : C(X, ℝ)) (hA : ∀ x, 0 < A x)
    (hR : ∀ x, 0 < R x) (trial : C(X, X)) (x : X) :
    0 < trialMatchedWeight A R hR trial x :=
  mul_pos (div_pos (hA (trial x)) (hR (trial x))) (hR x)

/-- The common event can depend on both the varied coordinates and the
collar variables. Its probability is measured under the full actual law. -/
theorem integral_mask_div_trialMatchedWeight_le (A R : C(X, ℝ)) (hA : ∀ x, 0 < A x)
    (hR : ∀ x, 0 < R x) (trial : C(X, X)) (B : C(X, ℝ)) (hB : ∀ x, 0 ≤ B x)
    (E : Set X) (hE : MeasurableSet E) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hprob : c * (∫ x, A x ∂μ) ≤ ∫ x in E, A x ∂μ)
    (hweight : ∀ x ∈ E, A x ≤ C * trialMatchedWeight A R hR trial x) :
    (∫ x, A x * B x ∂μ) / (∫ x, trialMatchedWeight A R hR trial x ∂μ) ≤
      (C / c) * expectation μ A B := by
  let P := trialMatchedWeight A R hR trial
  have hP := trialMatchedWeight_pos A R hA hR trial
  have hZ := partition_pos μ P hP
  have h := partition_le_of_weight_le_on μ A P (fun x => (hP x).le) E hE hc hC hprob hweight
  have hBμ : 0 ≤ expectation μ A B := by
    unfold expectation
    exact div_nonneg (integral_nonneg (fun x => mul_nonneg (hA x).le (hB x)))
      (partition_pos μ A hA).le
  change (∫ x, A x * B x ∂μ) / (∫ x, P x ∂μ) ≤ _
  calc
    _ = ((∫ x, A x ∂μ) / (∫ x, P x ∂μ)) * expectation μ A B := by
      unfold expectation
      field_simp [(partition_pos μ A hA).ne', hZ.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hZ).mpr h) hBμ

/-- A lower bound on the added cost and an upper bound on its mean under
the common exterior law control the two sides of the actual integral. -/
theorem partition_bounds_of_common_weight (W A G : C(X, ℝ))
    (hW : ∀ x, 0 < W x) (hA : ∀ x, A x = W x * Real.exp (-G x))
    {a b : ℝ} (ha : ∀ x, a ≤ G x) (hb : expectation μ W G ≤ b) :
    Real.exp (-b) * (∫ x, W x ∂μ) ≤ (∫ x, A x ∂μ) ∧
      (∫ x, A x ∂μ) ≤ Real.exp (-a) * (∫ x, W x ∂μ) := by
  let ν := normalizedLaw μ W
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_normalizedLaw μ W hW
  let F : C(X, ℝ) := ⟨fun x => Real.exp (-G x), G.continuous.neg.rexp⟩
  have hJ := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall (fun _ => Set.mem_univ _))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun ν G.continuous.neg)
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun ν F.continuous)
  change Real.exp (∫ x, -G x ∂ν) ≤ ∫ x, F x ∂ν at hJ
  have hG : (∫ x, G x ∂ν) ≤ b := (integral_normalizedLaw μ W hW G).trans_le hb
  have hWF : (∫ x, F x ∂ν) = (∫ x, A x ∂μ) / ∫ x, W x ∂μ := by
    rw [integral_normalizedLaw μ W hW F, expectation]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall (fun x => (hA x).symm))
  constructor
  · rw [integral_neg, hWF] at hJ
    exact (le_div_iff₀ (partition_pos μ W hW)).mp
      ((Real.exp_le_exp.mpr (neg_le_neg hG)).trans hJ)
  · rw [← integral_const_mul]
    apply integral_mono
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ A.continuous)
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ
        (W.continuous.const_mul _))
    intro x
    rw [hA, mul_comm (W x)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (ha x))) (hW x).le

/-- Normalization cancels the shared exterior integral even when both
added costs depend on the complete exterior configuration. -/
theorem partition_ratio_bounds_of_common_weight (W A R G H : C(X, ℝ))
    (hW : ∀ x, 0 < W x)
    (hA : ∀ x, A x = W x * Real.exp (-G x))
    (hR : ∀ x, R x = W x * Real.exp (-H x))
    {a b c d : ℝ} (ha : ∀ x, a ≤ G x) (hb : expectation μ W G ≤ b)
    (hc : ∀ x, c ≤ H x) (hd : expectation μ W H ≤ d) :
    Real.exp (c - b) ≤ (∫ x, A x ∂μ) / (∫ x, R x ∂μ) ∧
      (∫ x, A x ∂μ) / (∫ x, R x ∂μ) ≤ Real.exp (d - a) := by
  obtain ⟨hAlo, hAhi⟩ := partition_bounds_of_common_weight μ W A G hW hA ha hb
  obtain ⟨hRlo, hRhi⟩ := partition_bounds_of_common_weight μ W R H hW hR hc hd
  have hZ := partition_pos μ W hW
  have hRZ := partition_pos μ R (fun x => hR x ▸ mul_pos (hW x) (Real.exp_pos _))
  constructor
  · apply (le_div_iff₀ hRZ).mpr
    calc
      _ ≤ Real.exp (c - b) * (Real.exp (-c) * (∫ x, W x ∂μ)) := by gcongr
      _ = Real.exp (-b) * (∫ x, W x ∂μ) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := hAlo
  · apply (div_le_iff₀ hRZ).mpr
    calc
      _ ≤ Real.exp (-a) * (∫ x, W x ∂μ) := hAhi
      _ = Real.exp (d - a) * (Real.exp (-d) * (∫ x, W x ∂μ)) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := by gcongr

/-- A common scale in the two partitions and the power integral cancels
in the normalized likelihood moment. The exponent can be any real
number at least one. -/
theorem normalized_likelihood_moment_le (A R : C(X, ℝ))
    (hA : ∀ x, 0 < A x) (hR : ∀ x, 0 < R x) {p m M : ℝ} (hp : 1 ≤ p)
    (hm : 0 < m) (hAlo : m ≤ ∫ x, A x ∂μ) (hRhi : (∫ x, R x ∂μ) ≤ M)
    (hpow : (∫ x, A x ^ p / R x ^ (p - 1) ∂μ) ≤ M) :
    (∫ x, ((A x / (∫ y, A y ∂μ)) / (R x / (∫ y, R y ∂μ))) ^ p
      ∂normalizedLaw μ R) ≤ (M / m) ^ p := by
  let ZA := ∫ x, A x ∂μ
  let ZR := ∫ x, R x ∂μ
  have ha : 0 < ZA := partition_pos μ A hA
  have hr : 0 < ZR := partition_pos μ R hR
  have hM : 0 < M := hr.trans_le hRhi
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp
  let F : C(X, ℝ) := ⟨fun x => ((A x / ZA) / (R x / ZR)) ^ p,
    ((A.continuous.div_const ZA).div (R.continuous.div_const ZR)
      (fun x => (div_pos (hR x) hr).ne')).rpow_const
        (fun x => Or.inl (div_pos (div_pos (hA x) ha) (div_pos (hR x) hr)).ne')⟩
  change (∫ x, F x ∂normalizedLaw μ R) ≤ _
  rw [integral_normalizedLaw μ R hR F, expectation]
  have he (x : X) : R x * F x = (ZR ^ p / ZA ^ p) * (A x ^ p / R x ^ (p - 1)) := by
    change R x * ((A x / ZA) / (R x / ZR)) ^ p = _
    rw [Real.div_rpow (div_nonneg (hA x).le ha.le) (div_nonneg (hR x).le hr.le),
      Real.div_rpow (hA x).le ha.le, Real.div_rpow (hR x).le hr.le,
      show R x ^ p = R x ^ (p - 1) * R x by
        conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add (hR x), Real.rpow_one]]
    field_simp [(Real.rpow_pos_of_pos ha p).ne', (Real.rpow_pos_of_pos hr p).ne',
      (Real.rpow_pos_of_pos (hR x) (p - 1)).ne', (hR x).ne']
  simp_rw [he]
  rw [integral_const_mul, show ZR ^ p = ZR ^ (p - 1) * ZR by
    conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hr, Real.rpow_one]]
  change (ZR ^ (p - 1) * ZR / ZA ^ p) * (∫ x, A x ^ p / R x ^ (p - 1) ∂μ) / ZR ≤ _
  rw [show ∀ z : ℝ, (ZR ^ (p - 1) * ZR / ZA ^ p) * z / ZR =
    (ZR ^ (p - 1) / ZA ^ p) * z by
      intro z
      field_simp [hr.ne', (Real.rpow_pos_of_pos ha p).ne']]
  have hcoef : ZR ^ (p - 1) / ZA ^ p ≤ M ^ (p - 1) / m ^ p :=
    (div_le_div_of_nonneg_left (Real.rpow_nonneg hr.le _) (Real.rpow_pos_of_pos hm _)
      (Real.rpow_le_rpow hm.le hAlo hp0)).trans
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow hr.le hRhi hp1)
        (Real.rpow_nonneg hm.le _))
  have hmoment : 0 ≤ ∫ x, A x ^ p / R x ^ (p - 1) ∂μ :=
    integral_nonneg (fun x => div_nonneg (Real.rpow_nonneg (hA x).le _)
      (Real.rpow_nonneg (hR x).le _))
  calc
    _ ≤ (M ^ (p - 1) / m ^ p) * M := mul_le_mul hcoef hpow hmoment (by positivity)
    _ = (M / m) ^ p := by
      rw [Real.div_rpow hM.le hm.le, div_mul_eq_mul_div]
      congr 1
      conv_rhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add hM, Real.rpow_one]

end Comparison

section SeparatedInsertions

private theorem sub_le_mul_log_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x - y ≤ x * (Real.log x - Real.log y) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hx.le
  have hxy : x * (y / x - 1) = y - x := by field_simp [hx.ne']
  rw [hxy] at h'
  linarith

private theorem abs_sub_le_max_mul_abs_log_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |x - y| ≤ max x y * |Real.log x - Real.log y| := by
  rcases le_total y x with h | h
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy h))]
    exact sub_le_mul_log_sub hx hy
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hx h)), neg_sub, neg_sub]
    exact sub_le_mul_log_sub hy hx

/-- The interaction of two matched insertions splits into the actual
covariance and the mixed change of the same cut reference partition.
Here `Z` is the actual cut partition and `Z₁`, `Z₂`, `Z₁₂` are its
three matched comparisons. The marks are moments under the actual cut law. -/
theorem abs_matchedInsertion_sub_mul_le
    {Z Z₁ Z₂ Z₁₂ m₁ m₂ m₁₂ : ℝ}
    (hZ : 0 < Z) (hZ₁ : 0 < Z₁) (hZ₂ : 0 < Z₂) (hZ₁₂ : 0 < Z₁₂) :
    |(Z / Z₁₂) * m₁₂ - ((Z / Z₁) * m₁) * ((Z / Z₂) * m₂)| ≤
      (Z / Z₁₂) * |m₁₂ - m₁ * m₂| +
      max (Z / Z₁₂) ((Z / Z₁) * (Z / Z₂)) *
        |Real.log Z₁₂ + Real.log Z - (Real.log Z₁ + Real.log Z₂)| * |m₁ * m₂| := by
  have h₁ := div_pos hZ hZ₁
  have h₂ := div_pos hZ hZ₂
  have h₁₂ := div_pos hZ hZ₁₂
  have hlog : Real.log (Z / Z₁₂) - Real.log ((Z / Z₁) * (Z / Z₂)) =
      -(Real.log Z₁₂ + Real.log Z - (Real.log Z₁ + Real.log Z₂)) := by
    rw [Real.log_mul h₁.ne' h₂.ne', Real.log_div hZ.ne' hZ₁₂.ne',
      Real.log_div hZ.ne' hZ₁.ne', Real.log_div hZ.ne' hZ₂.ne']
    ring
  have hnorm := abs_sub_le_max_mul_abs_log_sub h₁₂ (mul_pos h₁ h₂)
  rw [hlog, abs_neg] at hnorm
  calc
    _ = |(Z / Z₁₂) * (m₁₂ - m₁ * m₂) +
        ((Z / Z₁₂) - (Z / Z₁) * (Z / Z₂)) * (m₁ * m₂)| := by ring_nf
    _ ≤ |(Z / Z₁₂) * (m₁₂ - m₁ * m₂)| +
        |((Z / Z₁₂) - (Z / Z₁) * (Z / Z₂)) * (m₁ * m₂)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg h₁₂.le, abs_mul]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hnorm (abs_nonneg _))

end SeparatedInsertions

section Fiber

variable {Y X : Type*} [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (ν : Measure Y) (μ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

/-- The trial may depend continuously on the held variables. The actual
trial weight and reference value are evaluated at the same fiber point. -/
theorem integral_trialMatchedWeight_varyingFiber (A R M : C(Y × X, ℝ))
    (hR : ∀ x, 0 < R x) (u₀ : C(Y, X)) :
    (∫ z, trialMatchedWeight A R hR
      ⟨fun z => (z.1, u₀ z.1), continuous_fst.prodMk (u₀.continuous.comp continuous_fst)⟩ z *
        M z ∂(ν.prod μ)) =
      ∫ y, A (y, u₀ y) * ((∫ x, R (y, x) * M (y, x) ∂μ) / R (y, u₀ y)) ∂ν := by
  let P := trialMatchedWeight A R hR
    ⟨fun z => (z.1, u₀ z.1), continuous_fst.prodMk (u₀.continuous.comp continuous_fst)⟩
  have hi : Integrable (fun z : Y × X ↦ P z * M z) (ν.prod μ) :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun (ν.prod μ)
      (P.continuous.mul M.continuous)
  change (∫ z, P z * M z ∂(ν.prod μ)) = _
  rw [integral_prod _ hi]
  congr 1
  funext y
  simp only [show ∀ x, P (y, x) = (A (y, u₀ y) / R (y, u₀ y)) * R (y, x) from fun _ => rfl,
    mul_assoc, integral_const_mul]
  ring

/-- The constant-trial specialization of the reference fiber identity. -/
theorem integral_trialMatchedWeight_fiber (A R : C(Y × X, ℝ))
    (hR : ∀ x, 0 < R x) (u₀ : X) :
    (∫ z, trialMatchedWeight A R hR
      ⟨fun z => (z.1, u₀), continuous_fst.prodMk continuous_const⟩ z ∂(ν.prod μ)) =
      ∫ y, A (y,u₀) * ((∫ x, R (y,x) ∂μ) / R (y,u₀)) ∂ν := by
  simpa using integral_trialMatchedWeight_varyingFiber ν μ A R 1 hR (ContinuousMap.const Y u₀)

end Fiber

section Cavity

open Finset Set Filter Mettapedia.ProbabilityTheory
open LocalConvexity CompactGibbsForcing CompactGibbsPolynomialMoments
open scoped ContDiff

variable {ι δ : Type*} [Fintype ι] [Fintype δ]

omit [Fintype ι] [Fintype δ] in
/-- The square of a force from exterior coordinates pays their
exponentially weighted mass. The distance to a set of cavity centers
can be used for the Lipschitz function r. -/
theorem exterior_force_square_le [PseudoMetricSpace ι] (D E : Finset ι)
    (J : ι → ι → ℝ) (r z : ι → ℝ) {η L : ℝ} (hη : 0 ≤ η) (hL : 0 ≤ L)
    (hJ : ∀ i k, 0 ≤ J i k) (hr : ∀ i, 0 ≤ r i)
    (hd : ∀ i k, r k ≤ r i + dist i k)
    (hrow : ∀ i ∈ D, ∑ k ∈ E, J i k * Real.exp (η*dist i k) ≤ L)
    (hcol : ∀ k ∈ E, ∑ i ∈ D, J i k ≤ L) :
    (∑ i ∈ D, Real.exp (-2*η*r i) * (∑ k ∈ E, J i k*z k)^2) ≤
      L^2 * ∑ k ∈ E, Real.exp (-η*r k) * (z k)^2 := by
  have hexp (a : ℝ) : Real.exp (a/2)^2 = Real.exp a := by
    rw [pow_two, ← Real.exp_add, show a/2+a/2=a by ring]
  have hsq (i : ι) (hi : i ∈ D) : (∑ k ∈ E, J i k*z k)^2 ≤
      L * ∑ k ∈ E, J i k * Real.exp (-η*dist i k) * (z k)^2 := by
    let u (k : ι) := Real.sqrt (J i k) * Real.exp ((η*dist i k)/2)
    let v (k : ι) := Real.sqrt (J i k) * Real.exp ((-η*dist i k)/2) * z k
    have huv (k : ι) : u k * v k = J i k*z k := by
      dsimp only [u,v]
      calc
        _ = (Real.sqrt (J i k))^2 *
            Real.exp ((η*dist i k)/2+(-η*dist i k)/2) * z k := by
          rw [Real.exp_add]
          ring
        _ = _ := by
          rw [Real.sq_sqrt (hJ i k), show (η*dist i k)/2+(-η*dist i k)/2=0 by ring,
            Real.exp_zero, mul_one]
    have hu (k : ι) : (u k)^2 = J i k * Real.exp (η*dist i k) := by
      dsimp only [u]
      rw [mul_pow, Real.sq_sqrt (hJ i k), hexp]
    have hv (k : ι) : (v k)^2 = J i k * Real.exp (-η*dist i k) * (z k)^2 := by
      dsimp only [v]
      rw [mul_pow, mul_pow, Real.sq_sqrt (hJ i k), hexp]
    have hh := Finset.sum_mul_sq_le_sq_mul_sq E u v
    simp_rw [huv,hu,hv] at hh
    refine hh.trans (mul_le_mul_of_nonneg_right (hrow i hi) ?_)
    exact sum_nonneg (fun k _ => mul_nonneg
      (mul_nonneg (hJ i k) (Real.exp_nonneg _)) (sq_nonneg _))
  have hdec (i k : ι) :
      Real.exp (-2*η*r i) * Real.exp (-η*dist i k) ≤ Real.exp (-η*r k) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left (hd i k) hη, mul_nonneg hη (hr i)]
  calc
    _ ≤ ∑ i ∈ D, Real.exp (-2*η*r i) *
        (L * ∑ k ∈ E, J i k * Real.exp (-η*dist i k) * (z k)^2) :=
      sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hsq i hi) (Real.exp_nonneg _))
    _ = L * ∑ k ∈ E, (∑ i ∈ D,
        J i k * (Real.exp (-2*η*r i) * Real.exp (-η*dist i k))) * (z k)^2 := by
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl (fun k _ => sum_congr rfl (fun i _ => by ring))
    _ ≤ L * ∑ k ∈ E, (L * Real.exp (-η*r k)) * (z k)^2 := by
      apply mul_le_mul_of_nonneg_left _ hL
      apply sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      calc
        _ ≤ ∑ i ∈ D, J i k * Real.exp (-η*r k) :=
          sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hdec i k) (hJ i k))
        _ = (∑ i ∈ D, J i k) * Real.exp (-η*r k) := (sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (hcol k hk) (Real.exp_nonneg _)
    _ = _ := by
      simp only [mul_assoc]
      rw [← mul_sum, ← mul_assoc, ← pow_two]

/-- Weighted quadratic exponential moment of the normalized product-ball
law. An exterior force at the comparison point pays only its weighted
square. The bound holds for signed mixed Hessians in the weighted pairing
under the stated lower bound. -/
theorem cavity_quadratic_moment {r R κ u : ℝ} (hr : 0 < r) (hrR : r < R)
    (hκ : 0 < κ) (hu : 0 ≤ u) (huκ : u ≤ κ / 4)
    (H : (ι → EuclideanSpace ℝ δ) → ℝ)
    (hH : ∀ z, ‖z‖ < R → ContDiffAt ℝ 2 H z)
    (w f : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hgap : ∀ z, ‖z‖ ≤ r → ∀ v, κ * mass (scale w v) ≤
      fderiv ℝ (fderiv ℝ H) z v (scale (fun i => (w i)^2) v))
    (hforce : ∀ z, |fderiv ℝ H 0 (scale (fun i => (w i)^2) z)| ≤
      ∑ i, (w i)^2 * f i * ‖z i‖) :
    let K := Metric.closedBall (0 : ι → EuclideanSpace ℝ δ) r
    let μ := (volume.restrict K).tilted (fun z => -H z)
    let Q : (ι → EuclideanSpace ℝ δ) → ℝ := (1/2 : ℝ) • square w 0
    (∫ z, Real.exp (u * Q z) ∂μ) ≤
      Real.exp (((Fintype.card δ:ℝ) * (∑ i, (w i)^2) / κ +
        (∑ i, (w i)^2 * (f i)^2) / κ^2) * u) := by
  intro K μ Q
  let F := ∑ i, (w i)^2 * (f i)^2
  let d := (Fintype.card δ:ℝ) * ∑ i, (w i)^2
  let W (z : ι → EuclideanSpace ℝ δ) := scale (fun i => (w i)^2) z
  have hK : IsCompact K := isCompact_closedBall _ _
  have hnorm (z : ι → EuclideanSpace ℝ δ) (hz : z ∈ K) : ‖z‖ ≤ r :=
    by simpa only [K, Metric.mem_closedBall, dist_zero_right] using hz
  have hQ : ContDiff ℝ ∞ Q := by
    change ContDiff ℝ ∞ (fun z => (1/2 : ℝ) • square w 0 z)
    exact (contDiff_square w 0).const_smul (1/2 : ℝ)
  have hQn (z : ι → EuclideanSpace ℝ δ) : 0 ≤ Q z :=
    mul_nonneg (by norm_num) (square_nonneg w 0 z)
  have hQeq (z : ι → EuclideanSpace ℝ δ) : 2 * Q z = mass (scale w z) := by
    change 2 * ((1/2 : ℝ) * square w 0 z) = _
    rw [square_eq_mass, sub_zero]
    ring
  have hQder (z : ι → EuclideanSpace ℝ δ) : fderiv ℝ Q z (W z) ≤ 2 * Q z := by
    change fderiv ℝ ((1/2 : ℝ) • square w 0) z (W z) ≤ _
    rw [fderiv_const_smul ((contDiff_square w 0).differentiable (by simp) z)]
    simp only [smul_apply, smul_eq_mul]
    have h := square_radial_upper w hw hw1 0 z
    simp only [sub_zero] at h
    change fderiv ℝ (square w 0) z (W z) ≤ 2 * square w 0 z at h
    change (1/2 : ℝ) * fderiv ℝ (square w 0) z (W z) ≤ 2 * ((1/2 : ℝ) * square w 0 z)
    linarith only [h]
  have hHc : ContinuousOn H K := fun z hz =>
    (hH z ((hnorm z hz).trans_lt hrR)).continuousAt.continuousWithinAt
  have : IsProbabilityMeasure μ := by
    dsimp only [μ,K]
    rw [LogConcave.volume_restrict_closedBall_eq_ball _ hr.ne']
    exact LogConcave.ball_tilted_probability _ hr hHc
  have hiH : IntegrableOn (fun z => Real.exp (-H z)) K :=
    hHc.neg.rexp.integrableOn_compact hK
  have hi (v : ℝ) : Integrable (fun z => Real.exp (v * Q z)) μ :=
    (LogConcave.memLp_tilted_compact volume (fun z => -H z) _
      (hQ.continuous.const_mul v).rexp hK 1).integrable le_rfl
  change (∫ z, Real.exp (u * Q z) ∂μ) ≤ Real.exp ((d / κ + F / κ^2) * u)
  apply ConditionalMoments.exponentialMoment_le_of_tiltedMean μ Q hQn hi hu
  intro v hv
  let J := H - v • Q
  have hJ (z : ι → EuclideanSpace ℝ δ) (hz : ‖z‖ < R) : ContDiffAt ℝ 1 J z :=
    ((hH z hz).of_le (by norm_num)).sub ((hQ.of_le (by simp)).contDiffAt.const_smul v)
  have hJC : ContinuousOn J K := fun z hz =>
    (hJ z ((hnorm z hz).trans_lt hrR)).continuousAt.continuousWithinAt
  have hrad (z : ι → EuclideanSpace ℝ δ) (hz : z ∈ K) :
      κ * Q z ≤ fderiv ℝ J z (W z) + F / κ := by
    have hseg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖t • z‖ ≤ r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans
        (by simpa only [one_mul] using hnorm z hz)
    have hg := weighted_gradient_lower H w z
      (fun t ht => hH _ ((hseg t ht).trans_lt hrR))
      (fun t ht => hgap _ (hseg t ht) z)
    have hy (i : ι) : ((w i)^2 * f i * ‖z i‖) ≤
        (κ/4)*((w i)^2 * ‖z i‖^2) + ((w i)^2 * (f i)^2)/κ := by
      apply (mul_le_mul_iff_right₀ hκ).mp
      have he : κ * ((κ/4)*((w i)^2 * ‖z i‖^2) + ((w i)^2 * (f i)^2)/κ) =
          (κ^2/4)*((w i)^2 * ‖z i‖^2) + (w i)^2 * (f i)^2 := by
        field_simp [hκ.ne']
      rw [he]
      nlinarith only [sq_nonneg (κ/2*w i*‖z i‖-w i*f i)]
    have hys := sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => hy i)
    rw [sum_add_distrib, ←mul_sum, ←sum_div] at hys
    have hm : (∑ i, (w i)^2 * ‖z i‖^2) = 2 * Q z := by
      rw [hQeq]
      simp only [mass, scale, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hm] at hys
    rw [←hQeq] at hg
    change (∑ i, (w i)^2 * f i * ‖z i‖) ≤ (κ/4)*(2*Q z) + F/κ at hys
    have hF := (neg_le_abs (fderiv ℝ H 0 (W z))).trans ((hforce z).trans hys)
    have ht1 := mul_le_mul_of_nonneg_left (hQder z) hv.1
    have ht2 := mul_le_mul_of_nonneg_right (hv.2.trans huκ) (hQn z)
    have hdH := (hH z ((hnorm z hz).trans_lt hrR)).differentiableAt (by norm_num)
    have hdQ := hQ.differentiable (by simp) z
    unfold J
    rw [fderiv_sub hdH (hdQ.const_smul v), fderiv_const_smul hdQ]
    simp only [sub_apply, smul_apply, smul_eq_mul]
    change κ * Q z ≤ fderiv ℝ H z (W z) - v * fderiv ℝ Q z (W z) + F / κ
    change κ*(2*Q z) ≤ fderiv ℝ H z (W z) - fderiv ℝ H 0 (W z) at hg
    nlinarith only [hg, hF, ht1, ht2]
  have hZint : IntegrableOn (fun z => Real.exp (-J z)) K := hJC.neg.rexp.integrableOn_compact hK
  have hW : Continuous W := by
    change Continuous (fun z : ι → EuclideanSpace ℝ δ => fun i => (w i)^2 • z i)
    exact continuous_pi (fun i => (continuous_apply i).const_smul ((w i)^2))
  have hder : ContinuousOn (fderiv ℝ J) K := fun z hz =>
    ((hJ z ((hnorm z hz).trans_lt hrR)).continuousAt_fderiv (by norm_num)).continuousWithinAt
  have hIR : IntegrableOn (fun z => fderiv ℝ J z (W z) * Real.exp (-J z)) K :=
    ((hder.clm_apply hW.continuousOn).mul hJC.neg.rexp).integrableOn_compact hK
  have hIQ : IntegrableOn (fun z => Q z * Real.exp (-J z)) K :=
    (hQ.continuous.continuousOn.mul hJC.neg.rexp).integrableOn_compact hK
  have hI : κ * (∫ z in K, Q z * Real.exp (-J z)) ≤
      (∫ z in K, fderiv ℝ J z (W z) * Real.exp (-J z)) +
        (F / κ) * (∫ z in K, Real.exp (-J z)) := by
    rw [←integral_const_mul, ←integral_const_mul, ←integral_add hIR (hZint.const_mul _)]
    apply setIntegral_mono_on (hIQ.const_mul _) (hIR.add (hZint.const_mul _)) hK.measurableSet
    intro z hz
    simpa only [Pi.add_apply, add_mul, mul_assoc] using
      mul_le_mul_of_nonneg_right (hrad z hz) (Real.exp_pos _).le
  have hs := block_radial_score_le hr hrR J hJ (fun i => (w i)^2) (fun i => sq_nonneg _)
    (fun i => by nlinarith only [hw i, hw1 i])
  have ht : μ.tilted (fun z => v * Q z) = (volume.restrict K).tilted (fun z => -J z) := by
    dsimp only [μ]
    rw [tilted_tilted hiH]
    congr 1
    funext z
    simp only [J, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,smul_eq_mul]
    ring
  have : IsProbabilityMeasure ((volume.restrict K).tilted (fun z => -J z)) := by
    dsimp only [K]
    rw [LogConcave.volume_restrict_closedBall_eq_ball _ hr.ne']
    exact LogConcave.ball_tilted_probability _ hr hJC
  have hZ : 0 < ∫ z in K, Real.exp (-J z) := LogConcave.integral_exp_pos_of_tilted_probability _ _
  rw [ht, LogConcave.integral_tilted_neg]
  apply (div_le_iff₀ hZ).mpr
  apply (mul_le_mul_iff_right₀ hκ).mp
  have he : κ * ((d / κ + F / κ^2) * (∫ z in K, Real.exp (-J z))) =
      (d + F / κ) * (∫ z in K, Real.exp (-J z)) := by field_simp [hκ.ne']
  rw [he]
  exact hI.trans (by dsimp only [K, d, W] at *; linarith only [hs])

end Cavity

section Wilson

open StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAveragedBlock SU2WilsonAveragedRooted
open SU2WilsonBlockPilot (SU2)
open WilsonKineticWinding (integerEnergy continuous_integerEnergy)
open WilsonRegionalMinimum (regionalSource wilsonPrefix)

/-- The complete kinetic reference on the physical rooted collar, with the
same source and normalized outgoing kernel as `regionalSource`. -/
def referenceRegionalWeight (n j k : ℕ) (s β t : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (ξ : RootConfig n) : C(D → SU2, ℝ) :=
  let U (u : D → SU2) := rootedSection n V (Function.updateFinset ξ D u)
  ⟨fun u => Real.exp (t * β * integerEnergy k T (U u)) *
    (Real.exp (-β * integerEnergy j Finset.univ (U u)) * density n s (V, U u)), by
    have hU : Continuous U := (continuous_rootedSection n V).comp
      (WilsonPinnedIntegral.continuous_updateFinset ξ D)
    fun_prop⟩

lemma referenceRegionalWeight_pos (n j k : ℕ) (s β t : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (ξ : RootConfig n) (u : D → SU2) : 0 < referenceRegionalWeight n j k s β t V T D ξ u :=
  mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) (density_pos _ _ _))

/-- In the exact trial quotient the shared kernel and selected source
cancel, including at a zero kernel mean. The incoming generated Wilson
weight remains as an exterior factor when the trial is fixed. -/
theorem wilson_trial_ratio_eq (n h j k : ℕ) (β₀ β' t : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (ξ : RootConfig n) (u : D → SU2) :
    let U := rootedSection n V (Function.updateFinset ξ D u)
    regionalSource n k (4 * β₀) β' t (wilsonPrefix n h β₀) V T D ξ u /
      referenceRegionalWeight n j k (4 * β₀) β' t V T D ξ u =
      coarseDensity (doubleIndex n) (4 * β₀) (wilsonPrefix n h β₀) U /
        Real.exp (-β' * integerEnergy j Finset.univ U) := by
  intro U
  let E := Real.exp (t * β' * integerEnergy k T U)
  let K := density n (4 * β₀) (V, U)
  let P := Real.exp (-β' * integerEnergy j Finset.univ U)
  let A := coarseDensity (doubleIndex n) (4 * β₀) (wilsonPrefix n h β₀) U
  have hE : E ≠ 0 := (Real.exp_pos _).ne'
  have hK : K ≠ 0 := (density_pos n (4 * β₀) (V, U)).ne'
  have hP : P ≠ 0 := (Real.exp_pos _).ne'
  change (E * (A * K)) / (E * (P * K)) = A / P
  field_simp [hE, hK, hP]

/-- A bound on the incoming weight on a common thermal set suffices for
the exact source-marked comparison. The large-field estimate is a
separate bound under the actual normalized collar law. -/
theorem integral_wilson_matchedDensity_le (n h j k : ℕ) (β₀ β' t : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (D : Finset (RootIndex n))
    (ξ : RootConfig n) (u₀ : D → SU2) (B : C(D → SU2, ℝ)) (hB : ∀ x, 0 ≤ B x)
    (E : Set (D → SU2)) (hE : MeasurableSet E) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    let A := regionalSource n k (4 * β₀) β' t (wilsonPrefix n h β₀) V T D ξ
    let R := referenceRegionalWeight n j k (4 * β₀) β' t V T D ξ
    let U (u : D → SU2) := rootedSection n V (Function.updateFinset ξ D u)
    let Q (u : D → SU2) := coarseDensity (doubleIndex n) (4 * β₀) (wilsonPrefix n h β₀) (U u) /
      Real.exp (-β' * integerEnergy j Finset.univ (U u))
    c * (∫ x, A x) ≤ (∫ x in E, A x) → (∀ x ∈ E, Q x ≤ C * Q u₀) →
    (∫ x, matchedDensity volume A R u₀ B x) ≤ (C / c) * expectation volume A B := by
  intro A R U Q hprob hQ
  have hA := WilsonRegionalMinimum.regionalSource_pos n k (4 * β₀) β' t
    (wilsonPrefix n h β₀) (WilsonRegionalMinimum.wilsonPrefix_pos n h β₀) V T D ξ
  have hR := referenceRegionalWeight_pos n j k (4 * β₀) β' t V T D ξ
  have hr (x : D → SU2) : A x / R x = Q x := wilson_trial_ratio_eq n h j k β₀ β' t V T D ξ x
  apply integral_matchedDensity_le volume A R hA hR u₀ B hB E hE hc hC hprob
  intro x hx
  apply (div_le_iff₀ (hR x)).mp
  rw [hr x, hr u₀]
  exact hQ x hx

end Wilson

section ReverseComparison

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedBlock
open SU2WilsonBlockPilot (SU2)
open SU2WilsonAveragedKernel (Z pairing rho rho_pos weight weight_pos Z_pos)
open SU2WilsonAveragedPaths (mean norm_mean_le)
open SU2WilsonAveragedClassical (softPenalty softPenalty_nonneg continuous_softPenalty
  relativeKernelCost relativeKernelCost_ge relativeKernelCost_le
  sum_relativeKernelCost_eq_log_density kernelCorrection kernelCorrection_le_of_threshold)
open SU2WilsonAveragedLaplace (History historyMeasure historyCost historyAction historyCost_bounds
  historyCost_zero
  linkCount relativeDensity relativeDensity_le_one relativeDensity_pos integral_exp_neg_historyCost)
open Finset
open scoped Quaternion InnerProductSpace

private theorem large_partition_of_negative_trial
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (L : C(X, ℝ)) (G : ℝ → C(X, ℝ)) (x : X) {δ B : ℝ}
    (hδ : 0 < δ) (hx : L x ≤ -δ)
    (hG : ∀ β ≥ B, ∀ y, G β y ≤ β * L y + β * δ / 8) :
    ∃ B₀ > 0, ∀ β ≥ B₀, Real.exp (β * δ / 2) ≤ ∫ y, Real.exp (-G β y) ∂μ := by
  let O := {y | L y < -3 * δ / 4}
  have hO : IsOpen O := isOpen_lt L.continuous continuous_const
  have hxO : x ∈ O := by change L x < -3 * δ / 4; linarith
  let c := μ.real O
  have hc : 0 < c := ENNReal.toReal_pos (hO.measure_pos μ ⟨x, hxO⟩).ne' (measure_ne_top μ O)
  refine ⟨max (max B 1) (|Real.log c| / (δ / 8)), by positivity, ?_⟩
  intro β hβ
  have hβ0 : 0 ≤ β := (zero_le_one.trans (le_max_right B 1)).trans
    ((le_max_left _ _).trans hβ)
  have hB : B ≤ β := (le_max_left B 1).trans ((le_max_left _ _).trans hβ)
  have hl := (div_le_iff₀ (show 0 < δ / 8 by positivity)).mp ((le_max_right _ _).trans hβ)
  have hi := CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (G β).continuous.neg.rexp
  have hs := setIntegral_mono_on (integrable_const (Real.exp (β * (5 * δ / 8)))).integrableOn
    hi.integrableOn hO.measurableSet (fun y hy => by
      apply Real.exp_le_exp.mpr
      change β * (5 * δ / 8) ≤ -G β y
      have hy' : β * L y ≤ β * (-3 * δ / 4) := mul_le_mul_of_nonneg_left hy.le hβ0
      linarith only [hG β hB y, hy'])
  rw [setIntegral_const, smul_eq_mul] at hs
  calc
    _ ≤ c * Real.exp (β * (5 * δ / 8)) := by
      rw [← Real.exp_log hc, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hl, neg_le_abs (Real.log c)])
    _ ≤ _ := hs.trans (setIntegral_le_integral hi (ae_of_all _ (fun y => (Real.exp_pos _).le)))

/-- The outgoing log cost in units of its aligned kernel product. -/
def outgoingCost (n : ℕ) (s : ℝ) (V : Field n) : C(Field (doubleIndex n), ℝ) :=
  ⟨fun U => -Real.log (density n s (V,U)) +
      (Fintype.card (Link 4 n) : ℝ) * Real.log (rho s (1 : ℍ) 1),
    ((((density n s).continuous.comp (continuous_const.prodMk continuous_id)).log
      (fun U => (density_pos n s (V,U)).ne')).neg.add continuous_const)⟩

theorem exp_neg_outgoingCost_eq (n : ℕ) (s : ℝ) (V : Field n) (U : Field (doubleIndex n)) :
    Real.exp (-outgoingCost n s V U) =
      density n s (V,U) / (rho s (1 : ℍ) 1) ^ Fintype.card (Link 4 n) := by
  change Real.exp (-(-Real.log (density n s (V,U)) +
    (Fintype.card (Link 4 n) : ℝ) * Real.log (rho s (1 : ℍ) 1))) = _
  rw [neg_add, neg_neg, ← sub_eq_add_neg, Real.exp_sub, Real.exp_log (density_pos n s (V,U)),
    ← Real.log_pow, Real.exp_log (pow_pos (rho_pos s (1 : ℍ) 1) _)]

open WilsonBlockGauge (referenceLift sum_referenceLift)
open SU2WilsonBlockIntegration (potential)
private theorem historyCost_at_unit_older (n : ℕ) (β : ℝ) (U : Field n) :
    historyCost n 0 β 4 (U, (1 : Field (doubleIndex n))) =
      (4 * β) * ∑ l, potential (U l) := by
  rw [historyCost_zero, SU2WilsonAveragedClassical.jointCost]
  simp only [SU2WilsonAveragedLimit.action_one, mul_zero, zero_add,
    SU2WilsonAveragedLimit.mean_one, SU2WilsonAveragedNormalizer.relativeKernelCost_eq,
    norm_one, mul_one, SU2WilsonAveragedClassical.pairing_one,
    SU2WilsonAveragedNormalizer.radialRemainder, sub_self, add_zero, ← mul_sum,
    SU2WilsonBlockIntegration.Thermal.potential_eq, SU2WilsonCoordinates.scalar_eq_quaternion_re]

private theorem outgoingCost_one_at_lift (n : ℕ) (s : ℝ) (B : Field n) :
    outgoingCost n s 1 (referenceLift B) = s * ∑ l, potential (B l) := by
  have he : outgoingCost n s 1 (referenceLift B) =
      ∑ l : Link 4 n, relativeKernelCost s (mean (referenceLift B) l) ((1 : Field n) l) :=
    (sum_relativeKernelCost_eq_log_density s 1 (referenceLift B)).symm
  rw [he]
  simp only [SU2WilsonAveragedRooted.mean_referenceLift,
    SU2WilsonAveragedNormalizer.relativeKernelCost_eq, SU2WilsonCoordinates.norm_quaternion,
    Pi.one_apply, SU2WilsonAveragedClassical.pairing_quaternion, mul_one, inv_one,
    SU2WilsonAveragedNormalizer.radialRemainder, sub_self, add_zero, ← mul_sum, sub_sub_cancel]

/-- In the joint comparison that freezes the older targets at identity,
the second-moment exponent on a reference lift has an exact incoming
coefficient of eight and an outgoing coefficient of one. Both kernels
in this evaluation have their original normalizers. -/
theorem squared_reference_exponent_at_lift (n : ℕ) (β : ℝ)
    (B : Field n) (E : Field (doubleIndex n) → ℝ) :
    historyCost (doubleIndex n) 0 β 4
        (referenceLift B, (1 : Field (doubleIndex (doubleIndex n)))) -
      2 * historyCost (doubleIndex n) 0 β 4
        ((1 : Field (doubleIndex n)), (1 : Field (doubleIndex (doubleIndex n)))) -
      outgoingCost n (4 * β) 1 (referenceLift B) -
      2 * β * (E (referenceLift B) - E 1) =
        28 * β * (∑ l, potential (B l)) -
          2 * β * (E (referenceLift B) - E 1) := by
  rw [historyCost_at_unit_older, historyCost_at_unit_older, outgoingCost_one_at_lift,
    sum_referenceLift B potential SU2WilsonAssembly.Periodic.potential_one]
  simp only [Pi.one_apply, SU2WilsonAssembly.Periodic.potential_one, sum_const_zero, mul_zero,
    sub_zero]
  ring

/-- The opposite second moment sees the same link-count gain when the
older field instead follows the full physical current field. -/
theorem squared_actual_exponent_at_lift (n : ℕ) (β : ℝ)
    (B : Field n) (E : Field (doubleIndex n) → ℝ) :
    let U := referenceLift B
    historyCost (doubleIndex n) 0 β 4 ((1 : Field (doubleIndex n)), referenceLift U) -
        2 * historyCost (doubleIndex n) 0 β 4 (U, referenceLift U) -
        outgoingCost n (4 * β) 1 U + β * (E U - E 1) =
      28 * β * (∑ l, potential (B l)) -
        4 * β * SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U +
        β * (E U - E 1) := by
  dsimp only
  have htarget (k : ℕ) (V : Field k) :
      historyCost k 0 β 4 (V, referenceLift V) =
        β * (4 * SU2WilsonAssembly.ScaleTwo.totalAction k V) := by
    rw [historyCost_zero, SU2WilsonAveragedClassical.jointCost,
      SU2WilsonAssembly.ScaleTwo.totalAction_referenceLift]
    simp only [SU2WilsonAveragedRooted.mean_referenceLift,
      SU2WilsonAveragedNormalizer.relativeKernelCost_eq, SU2WilsonCoordinates.norm_quaternion,
      SU2WilsonAveragedClassical.pairing_quaternion, mul_inv_cancel,
      SU2WilsonAssembly.Periodic.potential_one, sub_zero, sub_self, mul_zero, mul_one,
      SU2WilsonAveragedNormalizer.radialRemainder, add_zero, sum_const_zero]
  have hunit (k : ℕ) (V : Field k) :
      historyCost k 0 β 4 ((1 : Field k), referenceLift V) =
        β * (4 * SU2WilsonAssembly.ScaleTwo.totalAction k V) +
          (4 * β) * ∑ l, potential (V l) := by
    rw [historyCost_zero, SU2WilsonAveragedClassical.jointCost,
      SU2WilsonAssembly.ScaleTwo.totalAction_referenceLift]
    congr 1
    rw [← outgoingCost_one_at_lift]
    exact sum_relativeKernelCost_eq_log_density (4 * β) 1 (referenceLift V)
  rw [hunit, htarget, outgoingCost_one_at_lift,
    sum_referenceLift B potential SU2WilsonAssembly.Periodic.potential_one]
  ring

private lemma outgoingCost_bounds (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (V : Field n)
    (U : Field (doubleIndex n)) :
    s * softPenalty V U ≤ outgoingCost n s V U ∧
      outgoingCost n s V U ≤ s * softPenalty V U +
        (Fintype.card (Link 4 n) : ℝ) * kernelCorrection s := by
  have he : outgoingCost n s V U = ∑ l : Link 4 n, relativeKernelCost s (mean U l) (V l) :=
    (sum_relativeKernelCost_eq_log_density s V U).symm
  rw [he]
  have lo := sum_le_sum (s := (univ : Finset (Link 4 n))) (fun l _ =>
    relativeKernelCost_ge hs (norm_mean_le U l) (V l))
  have hi := sum_le_sum (s := (univ : Finset (Link 4 n))) (fun l _ =>
    relativeKernelCost_le hs (mean U l) (V l))
  rw [← mul_sum] at lo
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ] at hi
  exact ⟨lo, hi⟩

/-- Changing the incoming targets changes just these linear kernel
rows. The rows keep their actual path means, including a zero mean. -/
def incomingPatch {n : ℕ} (s : ℝ) (D : Finset (Link 4 n)) (U U₀ : Field n)
    (Y : Field (doubleIndex n)) : ℝ :=
  s * ∑ l ∈ D, (pairing (U₀ l) (mean Y l) - pairing (U l) (mean Y l))

/-- The cost of varying an older configuration against held target changes
is a sum of products of target chords and actual mean differences. -/
theorem abs_incomingPatch_sub_le {n : ℕ} (s : ℝ) (D : Finset (Link 4 n))
    (U U₀ : Field n) (Y Y' : Field (doubleIndex n)) :
    |incomingPatch s D U U₀ Y - incomingPatch s D U U₀ Y'| ≤
      |s| * ∑ l ∈ D, ‖SU2WilsonCoordinates.quaternion (U₀ l) -
        SU2WilsonCoordinates.quaternion (U l)‖ * ‖mean Y l - mean Y' l‖ := by
  unfold incomingPatch
  rw [← mul_sub, abs_mul, ← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg s)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  have he : pairing (U₀ l) (mean Y l) - pairing (U l) (mean Y l) -
      (pairing (U₀ l) (mean Y' l) - pairing (U l) (mean Y' l)) =
        ⟪SU2WilsonCoordinates.quaternion (U₀ l) - SU2WilsonCoordinates.quaternion (U l),
          mean Y l - mean Y' l⟫_ℝ := by
    simp only [pairing, inner_sub_left, inner_sub_right]
  rw [he]
  exact abs_real_inner_le_norm _ _

/-- At a unit trial target, the pairing has a squared target contact and
a term bilinear in the chord and the deviation of the mean. -/
theorem abs_pairing_target_sub_le (v w : SU2) (q : ℍ) :
    |pairing w q - pairing v q| ≤
      ‖SU2WilsonCoordinates.quaternion w - SU2WilsonCoordinates.quaternion v‖ ^ 2 / 2 +
        ‖SU2WilsonCoordinates.quaternion w - SU2WilsonCoordinates.quaternion v‖ *
          ‖q - SU2WilsonCoordinates.quaternion w‖ := by
  let a := SU2WilsonCoordinates.quaternion w - SU2WilsonCoordinates.quaternion v
  have hself : ⟪a, SU2WilsonCoordinates.quaternion w⟫_ℝ = ‖a‖ ^ 2 / 2 := by
    dsimp [a]
    rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_sq_real,
      SU2WilsonCoordinates.norm_quaternion, SU2WilsonCoordinates.norm_quaternion,
      real_inner_comm (SU2WilsonCoordinates.quaternion v) (SU2WilsonCoordinates.quaternion w)]
    ring
  have hpair : pairing w q - pairing v q =
      ⟪a, SU2WilsonCoordinates.quaternion w⟫_ℝ +
        ⟪a, q - SU2WilsonCoordinates.quaternion w⟫_ℝ := by
    simp only [pairing, a, inner_sub_left, inner_sub_right]
    ring
  rw [hpair, hself]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (div_nonneg (sq_nonneg ‖a‖) (by norm_num))]
  exact add_le_add le_rfl (abs_real_inner_le_norm _ _)

private theorem relativeKernelCost_sub_target (s : ℝ) (q : ℍ) (v w : SU2) :
    relativeKernelCost s q v - relativeKernelCost s q w =
      s * (pairing w q - pairing v q) := by
  unfold relativeKernelCost rho
  rw [Real.log_div (weight_pos s q v).ne' (Z_pos s q).ne',
    Real.log_div (weight_pos s q w).ne' (Z_pos s q).ne']
  simp only [weight, ContinuousMap.coe_mk, Real.log_exp]
  ring

theorem historyCost_zero_sub_eq_incomingPatch {n : ℕ} (β α : ℝ)
    (D : Finset (Link 4 n)) (U U₀ : Field n) (Y : Field (doubleIndex n))
    (hD : ∀ l ∉ D, U₀ l = U l) :
    historyCost n 0 β α (U,Y) - historyCost n 0 β α (U₀,Y) =
      incomingPatch (α * β) D U U₀ Y := by
  rw [historyCost_zero, historyCost_zero]
  unfold SU2WilsonAveragedClassical.jointCost incomingPatch
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  simp_rw [relativeKernelCost_sub_target]
  rw [← Finset.mul_sum]
  congr 1
  exact (Finset.sum_subset (Finset.subset_univ D) (fun l _ hl => by rw [hD l hl, sub_self])).symm

/-- Two disjoint edits of the incoming targets are additive in their
literal common older field, including the normalized radial factors. -/
theorem incomingPatch_union {n : ℕ} (s : ℝ)
    {D₁ D₂ : Finset (Link 4 n)} (hD : Disjoint D₁ D₂)
    (U U₁ U₂ U₁₂ : Field n) (Y : Field (doubleIndex n))
    (h₁ : ∀ l ∈ D₁, U₁₂ l = U₁ l) (h₂ : ∀ l ∈ D₂, U₁₂ l = U₂ l) :
    incomingPatch s (D₁ ∪ D₂) U U₁₂ Y =
      incomingPatch s D₁ U U₁ Y + incomingPatch s D₂ U U₂ Y := by
  classical
  unfold incomingPatch
  rw [Finset.sum_union hD, mul_add]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun l hl => by rw [h₁ l hl]
  · congr 1
    exact Finset.sum_congr rfl fun l hl => by rw [h₂ l hl]

/-- The mixed log change of the lifted matched comparisons contains only
the mixed completed-reference energy. The incoming terms use the same
physical older field and the outgoing and source factors are common. -/
theorem mixed_incomingPatch_exponent_eq {n : ℕ} (s β' : ℝ)
    {D₁ D₂ : Finset (Link 4 n)} (hD : Disjoint D₁ D₂)
    (U U₁ U₂ U₁₂ : Field n) (Y : Field (doubleIndex n)) (E : Field n → ℝ)
    (h₁ : ∀ l ∈ D₁, U₁₂ l = U₁ l) (h₂ : ∀ l ∈ D₂, U₁₂ l = U₂ l) :
    (incomingPatch s (D₁ ∪ D₂) U U₁₂ Y - β' * (E U - E U₁₂)) -
        (incomingPatch s D₁ U U₁ Y - β' * (E U - E U₁)) -
        (incomingPatch s D₂ U U₂ Y - β' * (E U - E U₂)) =
      β' * (E U₁₂ + E U - E U₁ - E U₂) := by
  rw [incomingPatch_union s hD U U₁ U₂ U₁₂ Y h₁ h₂]
  ring

/-- The two-erasure interpolation separates the completed current energy
and common factors from the four older costs. At `t₁ = 1` the older factor
depends only on the two trials with the first region erased. -/
theorem matchedIncoming_corners_factor {n : ℕ} (β α β' t₁ t₂ : ℝ)
    (D₁ D₂ D₁₂ : Finset (Link 4 n)) (U U₁ U₂ U₁₂ : Field n)
    (Y : Field (doubleIndex n))
    (h₁ : ∀ l ∉ D₁, U₁ l = U l) (h₂ : ∀ l ∉ D₂, U₂ l = U l)
    (h₁₂ : ∀ l ∉ D₁₂, U₁₂ l = U l)
    (E : Field n → ℝ) (a : ℝ) :
    let Δ₁ := incomingPatch (α * β) D₁ U U₁ Y - β' * (E U - E U₁)
    let Δ₂ := incomingPatch (α * β) D₂ U U₂ Y - β' * (E U - E U₂)
    let Δ₁₂ := incomingPatch (α * β) D₁₂ U U₁₂ Y - β' * (E U - E U₁₂)
    let F (W : Field n) := β' * E W - historyCost n 0 β α (W,Y)
    (Real.exp (-historyCost n 0 β α (U,Y)) *
      Real.exp (t₁ * Δ₁ + t₂ * Δ₂ + t₁ * t₂ * (Δ₁₂ - Δ₁ - Δ₂))) * a =
      Real.exp ((1 - t₁) * ((1 - t₂) * F U + t₂ * F U₂) +
        t₁ * ((1 - t₂) * F U₁ + t₂ * F U₁₂)) *
        (Real.exp (-β' * E U) * a) := by
  dsimp only
  rw [← historyCost_zero_sub_eq_incomingPatch β α D₁ U U₁ Y h₁,
    ← historyCost_zero_sub_eq_incomingPatch β α D₂ U U₂ Y h₂,
    ← historyCost_zero_sub_eq_incomingPatch β α D₁₂ U U₁₂ Y h₁₂]
  simp only [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The matched older integral at a held exterior keeps the precise trial
partition over the same older variables. The older field map can insert
arbitrary fixed exterior values before this integration. -/
theorem integral_incomingPatch_weight_eq_on {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {n : ℕ} (Y : X → History n 0)
    (β α β' : ℝ) (D : Finset (Link 4 n)) (U U₀ : Field n)
    (hD : ∀ l ∉ D, U₀ l = U l) (E : Field n → ℝ) (a : ℝ) :
    (∫ x, (Real.exp (-historyCost n 0 β α (U,Y x)) * a) *
      Real.exp (incomingPatch (α * β) D U U₀ (Y x) - β' * (E U - E U₀)) ∂μ) =
      (∫ x, Real.exp (-historyCost n 0 β α (U₀,Y x)) ∂μ) *
        (Real.exp (-β' * (E U - E U₀)) * a) := by
  rw [← integral_mul_const]
  apply integral_congr_ae
  exact ae_of_all μ (fun x => by
    change (Real.exp (-historyCost n 0 β α (U,Y x)) * a) *
        Real.exp (incomingPatch (α * β) D U U₀ (Y x) - β' * (E U - E U₀)) =
      Real.exp (-historyCost n 0 β α (U₀,Y x)) *
        (Real.exp (-β' * (E U - E U₀)) * a)
    rw [← historyCost_zero_sub_eq_incomingPatch β α D U U₀ (Y x) hD]
    rw [mul_right_comm, ← Real.exp_add, ← mul_assoc, ← Real.exp_add]
    refine congrArg (fun x : ℝ => Real.exp x * a) ?_
    ring)

/-- Restore the literal older Haar field in the matched comparison.
The common factors can contain the whole outgoing kernel, source and
cutoffs. Only the positive factor at the trial is used in cancellation. -/
theorem integral_incomingPatch_weight_eq {n : ℕ}
    (β α β' : ℝ) (D : Finset (Link 4 n)) (U U₀ : Field n)
    (hD : ∀ l ∉ D, U₀ l = U l) (E : Field n → ℝ) (a a₀ : ℝ) (ha₀ : a₀ ≠ 0) :
    (∫ Y : History n 0, (Real.exp (-historyCost n 0 β α (U,Y)) * a) *
      Real.exp (incomingPatch (α * β) D U U₀ Y - β' * (E U - E U₀))
        ∂historyMeasure n 0) =
      (relativeDensity n 0 β α U₀ * a₀ / (Real.exp (-β' * E U₀) * a₀)) *
        (Real.exp (-β' * E U) * a) := by
  rw [integral_incomingPatch_weight_eq_on (historyMeasure n 0) (fun Y : History n 0 => Y)
    β α β' D U U₀ hD E a, integral_exp_neg_historyCost, mul_div_mul_right _ _ ha₀]
  have hE : Real.exp (-β' * (E U - E U₀)) =
      Real.exp (-β' * E U) / Real.exp (-β' * E U₀) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hE]
  ring

open SU2WilsonAveragedRootedHistory (NoiseConfig)
open SU2WilsonAveragedFixedRoot (fixedRootMap fixedCost fixedWeight relativeDensity_eq_fixedIntegral)

/-- Compare two actual first Wilson marginals through a single older-field
law. The synthetic common cost cancels from the ratio. Both original
normalized kernels are kept in the added costs. -/
theorem entry_relativeDensity_ratio_of_common_cost (n : ℕ) (β : ℝ) (U V : Field n)
    (G : C(NoiseConfig n 0, ℝ)) {a b c d : ℝ} :
    let W : C(NoiseConfig n 0, ℝ) := ⟨fun u => Real.exp (-G u), G.continuous.neg.rexp⟩
    let J := fixedCost n 0 β 4 U - G
    let K := fixedCost n 0 β 4 V - G
    (∀ u, a ≤ J u) → expectation volume W J ≤ b →
    (∀ u, c ≤ K u) → expectation volume W K ≤ d →
    Real.exp (c - b) ≤ relativeDensity n 0 β 4 U / relativeDensity n 0 β 4 V ∧
      relativeDensity n 0 β 4 U / relativeDensity n 0 β 4 V ≤ Real.exp (d - a) := by
  intro W J K ha hb hc hd
  have hW (u : NoiseConfig n 0) : 0 < W u := Real.exp_pos _
  have hweight (B : Field n) (u : NoiseConfig n 0) :
      fixedWeight n 0 β 4 B u = W u * Real.exp (-(fixedCost n 0 β 4 B - G) u) := by
    change Real.exp (-fixedCost n 0 β 4 B u) =
      Real.exp (-G u) * Real.exp (-(fixedCost n 0 β 4 B u - G u))
    rw [← Real.exp_add]
    congr 1
    ring
  rw [relativeDensity_eq_fixedIntegral, relativeDensity_eq_fixedIntegral]
  exact partition_ratio_bounds_of_common_weight volume W _ _ J K hW
    (hweight U) (hweight V) ha hb hc hd

/-- A translation of the older rooted Haar variables can be chosen
separately for each current field and its trial. The exact matched fiber
keeps the reference difference and the common factor at the current field. -/
theorem integral_translated_matchedFiber_eq {n : ℕ}
    (β α β' : ℝ) (B U U₀ : Field n) (E : Field n → ℝ)
    (a : ℝ) (g : NoiseConfig n 0) :
    (∫ u : NoiseConfig n 0, Real.exp (-historyCost n 0 β α
      (U₀, fixedRootMap n 0 B (g * u))) * (Real.exp (-β' * (E U - E U₀)) * a)) =
      relativeDensity n 0 β α U₀ * (Real.exp (-β' * (E U - E U₀)) * a) := by
  let f (u : NoiseConfig n 0) := Real.exp (-historyCost n 0 β α (U₀, fixedRootMap n 0 B u))
  change (∫ u, f (g * u) * (Real.exp (-β' * (E U - E U₀)) * a)) = _
  rw [integral_mul_const, integral_mul_left_eq_self f g]
  exact congrArg (fun r => r * (Real.exp (-β' * (E U - E U₀)) * a))
    (SU2WilsonAveragedMarginalCurvature.relativeDensity_eq_referenceIntegral n 0 β α U₀ B).symm

variable {X : Type*} [TopologicalSpace X]

/-- The actual generated Wilson density times the next normalized kernel,
with all aligned vacuum factors divided out. -/
def collarActual (n j : ℕ) (β : ℝ) (V : Field n)
    (U : C(X, Field (doubleIndex n))) : C(X, ℝ) :=
  (relativeDensity (doubleIndex n) j β 4).comp U *
    ⟨fun x => Real.exp (-outgoingCost n (4*β) V (U x)),
      ((outgoingCost n (4*β) V).continuous.comp U.continuous).neg.rexp⟩

abbrev firstCollarActual (n : ℕ) (β : ℝ) (V : Field n)
    (U : C(X, Field (doubleIndex n))) : C(X, ℝ) :=
  collarActual n 0 β V U

/-- The completed reference times the same outgoing kernel. -/
def collarReference (n : ℕ) (β : ℝ) (V : Field n)
    (U : C(X, Field (doubleIndex n))) (E : C(Field (doubleIndex n), ℝ)) : C(X, ℝ) :=
  ⟨fun x => Real.exp (-β * E (U x) - outgoingCost n (4*β) V (U x)),
    (((E.continuous.comp U.continuous).const_mul (-β)).sub
      ((outgoingCost n (4*β) V).continuous.comp U.continuous)).rexp⟩

lemma collarReference_pos (n : ℕ) (β : ℝ) (V : Field n)
    (U : C(X, Field (doubleIndex n))) (E : C(Field (doubleIndex n), ℝ)) (x : X) :
    0 < collarReference n β V U E x := Real.exp_pos _

abbrev firstCollarReference (n : ℕ) (β : ℝ) (V : Field n)
    (U : C(X, Field (doubleIndex n))) (E : C(Field (doubleIndex n), ℝ)) : C(X, ℝ) :=
  collarReference n β V U E

lemma firstCollarReference_pos (n : ℕ) (β : ℝ) (V : Field n)
    (U : C(X, Field (doubleIndex n))) (E : C(Field (doubleIndex n), ℝ)) (x : X) :
    0 < firstCollarReference n β V U E x := collarReference_pos n β V U E x

theorem trialMatchedWeight_collar_apply (n j : ℕ) (β : ℝ) (V : Field n)
    (U : C(X, Field (doubleIndex n))) (E : C(Field (doubleIndex n), ℝ))
    (trial : C(X, X)) (x : X) :
    trialMatchedWeight (collarActual n j β V U) (collarReference n β V U E)
      (collarReference_pos n β V U E) trial x =
      relativeDensity (doubleIndex n) j β 4 (U (trial x)) *
        Real.exp (-outgoingCost n (4*β) V (U x) - β * (E (U x) - E (U (trial x)))) := by
  simp only [trialMatchedWeight, collarActual, collarReference,
    ContinuousMap.mul_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [mul_div_assoc, ← Real.exp_sub, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The leading cost of the varying-trial comparison uses the older
cost at the trial field and the outgoing cost at the physical field. -/
def collarClassicalTrial (n j : ℕ) (V : Field n) (U : C(X, Field (doubleIndex n)))
    (E : C(Field (doubleIndex n), ℝ)) (trial : C(X, X)) :
    C(X × History (doubleIndex n) j, ℝ) :=
  ⟨fun p => historyAction (doubleIndex n) j 4 (U (trial p.1),p.2) +
      4 * softPenalty V (U p.1) + (E (U p.1) - E (U (trial p.1))), by
    have hu := U.continuous.comp (trial.continuous.comp
      (continuous_fst : Continuous (Prod.fst : X × History (doubleIndex n) j → X)))
    have hv := U.continuous.comp
      (continuous_fst : Continuous (Prod.fst : X × History (doubleIndex n) j → X))
    exact (((historyAction (doubleIndex n) j 4).continuous.comp
      (hu.prodMk continuous_snd)).add
      ((continuous_softPenalty.comp (continuous_const.prodMk hv)).const_mul 4)).add
      ((E.continuous.comp hv).sub (E.continuous.comp hu))⟩

abbrev firstCollarClassicalTrial (n : ℕ) (V : Field n) (U : C(X, Field (doubleIndex n)))
    (E : C(Field (doubleIndex n), ℝ)) (trial : C(X, X)) :
    C(X × History (doubleIndex n) 0, ℝ) :=
  collarClassicalTrial n 0 V U E trial

/-- A negative classical trial forces exponential growth of the reverse
ratio at each fixed geometry and finite incoming history. -/
theorem reverse_collar_partition_ge_of_negative_cost
    [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (n j : ℕ) (V : Field n) (U : C(X, Field (doubleIndex n)))
    (E : C(Field (doubleIndex n), ℝ)) (trial : C(X, X))
    (w : X × History (doubleIndex n) j) {δ : ℝ} (hδ : 0 < δ)
    (hw : collarClassicalTrial n j V U E trial w ≤ -δ) :
    ∃ B₀ > 0, ∀ β ≥ B₀,
      let A := collarActual n j β V U
      let R := collarReference n β V U E
      Real.exp (β * δ / 2) ≤
        (∫ x, trialMatchedWeight A R (collarReference_pos n β V U E) trial x ∂μ) /
          (∫ x, A x ∂μ) := by
  let Y := History (doubleIndex n) j
  let olderHaar := historyMeasure (doubleIndex n) j
  let ν := μ.prod olderHaar
  let L := collarClassicalTrial n j V U E trial
  let G (β : ℝ) : C(X × Y, ℝ) :=
    (historyCost (doubleIndex n) j β 4).comp
      ((U.comp trial).comp ContinuousMap.fst |>.prodMk ContinuousMap.snd) +
      ((outgoingCost n (4*β) V).comp U).comp ContinuousMap.fst +
      (β • (E.comp U - (E.comp U).comp trial)).comp ContinuousMap.fst
  let N : ℝ := (linkCount (doubleIndex n) j : ℝ) + Fintype.card (Link 4 n)
  let ε := δ / (8 * (N + 1))
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hε : 0 < ε := by dsimp only [ε]; positivity
  let B := SU2WilsonAveragedClassical.correctionThreshold 4 ε
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hG : ∀ β ≥ B, ∀ p, G β p ≤ β * L p + β * δ / 8 := by
    intro β hβ p
    have hb := (hB.trans_le hβ).le
    have hi := (historyCost_bounds (doubleIndex n) hb (by norm_num : 0 ≤ (4 : ℝ)) j
      (U (trial p.1)) p.2).2
    have ho := (outgoingCost_bounds n (show 0 ≤ 4*β by positivity) V (U p.1)).2
    have he := (kernelCorrection_le_of_threshold (by norm_num : 0 ≤ (4 : ℝ)) hε hβ).2
    have hc := mul_le_mul_of_nonneg_left he hN
    have heq : 8 * (N + 1) * ε = δ := by dsimp only [ε]; field_simp
    have hδε := congrArg (fun v : ℝ => β * v / 8) heq
    change historyCost (doubleIndex n) j β 4 (U (trial p.1), p.2) +
      outgoingCost n (4*β) V (U p.1) +
      β*(E (U p.1) - E (U (trial p.1))) ≤
        β * (historyAction (doubleIndex n) j 4 (U (trial p.1), p.2) +
          4 * softPenalty V (U p.1) + (E (U p.1) - E (U (trial p.1)))) + β*δ/8
    dsimp only [N] at hc hδε
    nlinarith only [hi, ho, hc, hδε, mul_nonneg hb hε.le]
  obtain ⟨B₀, hB₀, hlarge⟩ := large_partition_of_negative_trial ν L G w hδ hw hG
  refine ⟨B₀, hB₀, ?_⟩
  intro β hβ A R
  let P := trialMatchedWeight A R (collarReference_pos n β V U E) trial
  have hb := (hB₀.trans_le hβ).le
  have ho (x : X) : 0 ≤ outgoingCost n (4*β) V (U x) :=
    (mul_nonneg (by positivity) (softPenalty_nonneg V (U x))).trans
      (outgoingCost_bounds n (by positivity) V (U x)).1
  have hA (x : X) : 0 < A x :=
    mul_pos (relativeDensity_pos _ _ _ _ (U x)) (Real.exp_pos _)
  have hZ := partition_pos μ A hA
  have hZa : (∫ x, A x ∂μ) ≤ 1 := by
    have hle (x : X) : A x ≤ 1 := by
      change relativeDensity (doubleIndex n) j β 4 (U x) *
          Real.exp (-outgoingCost n (4*β) V (U x)) ≤ 1
      exact (mul_le_mul (relativeDensity_le_one _ _ hb (by norm_num) _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ho x))) (Real.exp_pos _).le zero_le_one).trans_eq
        (mul_one 1)
    simpa using integral_mono (CompactTransferGap.IntegralKernel.integrable_continuous_fun μ
      A.continuous) (integrable_const (1 : ℝ)) hle
  have hi : Integrable (fun p : X × Y => Real.exp (-G β p)) (μ.prod olderHaar) :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun ν (G β).continuous.neg.rexp
  have hfold : (∫ p, Real.exp (-G β p) ∂ν) = ∫ x, P x ∂μ := by
    change (∫ p : X × Y, Real.exp (-G β p) ∂(μ.prod olderHaar)) = _
    rw [integral_prod _ hi]
    apply integral_congr_ae (ae_of_all _ (fun x => ?_))
    have he (y : Y) : Real.exp (-G β (x,y)) =
        Real.exp (-historyCost (doubleIndex n) j β 4 (U (trial x),y)) *
          Real.exp (-outgoingCost n (4*β) V (U x) - β * (E (U x) - E (U (trial x)))) := by
      rw [← Real.exp_add]
      congr 1
      change -(historyCost (doubleIndex n) j β 4 (U (trial x),y) +
        outgoingCost n (4*β) V (U x) + β * (E (U x) - E (U (trial x)))) = _
      ring
    simp_rw [he]
    rw [integral_mul_const, integral_exp_neg_historyCost]
    exact (trialMatchedWeight_collar_apply n j β V U E trial x).symm
  change _ ≤ (∫ x, P x ∂μ) / ∫ x, A x ∂μ
  apply (le_div_iff₀ hZ).mpr
  rw [← hfold]
  exact (mul_le_mul_of_nonneg_left hZa (Real.exp_pos _).le).trans
    (by simpa only [mul_one] using hlarge β hβ)

/-- First-entry specialization of the negative-trial comparison. -/
theorem reverse_trial_partition_ge_of_negative_cost
    [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (n : ℕ) (V : Field n) (U : C(X, Field (doubleIndex n)))
    (E : C(Field (doubleIndex n), ℝ)) (trial : C(X, X))
    (w : X × History (doubleIndex n) 0) {δ : ℝ} (hδ : 0 < δ)
    (hw : firstCollarClassicalTrial n V U E trial w ≤ -δ) :
    ∃ B₀ > 0, ∀ β ≥ B₀,
      let A := firstCollarActual n β V U
      let R := firstCollarReference n β V U E
      Real.exp (β * δ / 2) ≤
        (∫ x, trialMatchedWeight A R (firstCollarReference_pos n β V U E) trial x ∂μ) /
          (∫ x, A x ∂μ) :=
  reverse_collar_partition_ge_of_negative_cost μ n 0 V U E trial w hδ hw

end ReverseComparison

section FlatComparison

open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonAveragedBlock
open SU2WilsonAveragedHaarHistory (HistoryTangent)
open SU2WilsonCoordinates (Vector vectorL)
open WilsonFlatKineticElimination
open WilsonKineticWinding (integerEnergy)
open Mettapedia.Analysis.HilbertQuadraticElimination (exists_shift cost_split eliminated_le)
open scoped Classical

/-- The matched incoming quadratic keeps the actual completed reference
difference between the current tangent and the trial tangent. -/
def matchedQuadratic {n : ℕ} (j : ℕ) (B : Field n)
    (A A₀ : Link 4 n → Vector) (x : HistoryTangent n j) : ℝ :=
  ‖rowL n j 4 B (A₀, x)‖ ^ 2 / 2 +
    (generatedQuadratic n j 4 B A - generatedQuadratic n j 4 B A₀)

/-- The full winding reference realizes the matching term at every flat
holonomy, in the same half-Hessian convention as the Wilson rows. -/
theorem matchedQuadratic_eq_completedReference_jet {n : ℕ} (j : ℕ) (B : Field n)
    (hB : SU2WilsonAssembly.ScaleTwo.totalAction n B = 0)
    (A A₀ : Link 4 n → Vector) (x : HistoryTangent n j) :
    matchedQuadratic j B A A₀ x = (‖rowL n j 4 B (A₀, x)‖ ^ 2 +
      deriv (deriv (fun t : ℝ =>
        integerEnergy j Finset.univ (WilsonKineticResponse.rotate B (t • A)))) 0 -
      deriv (deriv (fun t : ℝ =>
        integerEnergy j Finset.univ (WilsonKineticResponse.rotate B (t • A₀)))) 0) / 2 := by
  have h (D : Link 4 n → Vector) : deriv (deriv (fun t : ℝ =>
        integerEnergy j Finset.univ (WilsonKineticResponse.rotate B (t • D)))) 0 =
      2 * generatedQuadratic n j 4 B D := by
    simpa only [integerEnergy] using
      (WilsonKineticWinding.integerEnergy_hessian_eq_generated j B hB D).deriv
  rw [h A, h A₀, matchedQuadratic]
  ring

/-- The same shift of the older Gaussian variables matches the costs for
every older fluctuation and for an arbitrary pair of current tangents. -/
theorem exists_matchedGaussianTranslation {n : ℕ} (j : ℕ) (B : Field n)
    (A A₀ : Link 4 n → Vector) :
    ∃ Δ : HistoryTangent n j, ∀ x : HistoryTangent n j,
      matchedQuadratic j B A A₀ (x + Δ) = ‖rowL n j 4 B (A, x)‖ ^ 2 / 2 := by
  obtain ⟨m, hm⟩ := exists_shift (noiseRows n j 4 B) (retainedRows n j 4 B A)
  obtain ⟨m₀, hm₀⟩ := exists_shift (noiseRows n j 4 B) (retainedRows n j 4 B A₀)
  refine ⟨m₀ - m, fun x => ?_⟩
  rw [matchedQuadratic, rowL_split, cost_split _ _ m₀ hm₀, rowL_split, cost_split _ _ m hm,
    show x + (m₀ - m) - m₀ = x - m by abel]
  unfold generatedQuadratic
  ring

/-- Integrate the older Gaussian first. Every common current factor
remains in the fiber identity, including a cutoff on the current field. -/
theorem integral_matchedGaussian_eq {n : ℕ} (j : ℕ) (B : Field n)
    (A A₀ : Link 4 n → Vector) (β K : ℝ) :
    (∫ x : HistoryTangent n j, K * Real.exp (-β * matchedQuadratic j B A A₀ x)) =
      ∫ x : HistoryTangent n j, K * Real.exp (-β * (‖rowL n j 4 B (A, x)‖ ^ 2 / 2)) := by
  obtain ⟨Δ, hΔ⟩ := exists_matchedGaussianTranslation j B A A₀
  let f (x : HistoryTangent n j) := K * Real.exp (-β * matchedQuadratic j B A A₀ x)
  change (∫ x, f x) = _
  rw [← integral_add_right_eq_self f Δ]
  simp only [f, hΔ]

/-- The full matched quadratic has the same lower bound on current
coordinate mass as the original quadratic, for every older fluctuation. -/
theorem matchedFlat_current_gap (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V = 0)
    (a : SU2WilsonAveragedRooted.Tangent n) (A₀ : Link 4 (doubleIndex n) → Vector)
    (x : HistoryTangent (doubleIndex n) j) :
    4 * SU2WilsonAveragedStiffness.uniformConditionalRate 4 * SU2HaarLaplace.coordinateMass a ≤
      2 * matchedQuadratic j (referenceLift V) (fun e => vectorL (rootJet n a e)) A₀ x +
        4 * WilsonFlatKineticComparison.countingMass (rootBlockL n V a) := by
  have h₀ : 2 * generatedQuadratic (doubleIndex n) j 4 (referenceLift V) A₀ ≤
      ‖rowL (doubleIndex n) j 4 (referenceLift V) (A₀, x)‖ ^ 2 := by
    rw [rowL_split]
    unfold generatedQuadratic
    linarith only [eliminated_le (noiseRows _ j 4 (referenceLift V))
      (retainedRows _ j 4 (referenceLift V) A₀) x]
  unfold matchedQuadratic
  linarith only [h₀, generated_conditional_coercivity (α := 4) (δ := 4)
    (by norm_num) (by norm_num) n j V hV a]

end FlatComparison

end Mettapedia.QuantumTheory.YangMills.WilsonMatchedCollar
