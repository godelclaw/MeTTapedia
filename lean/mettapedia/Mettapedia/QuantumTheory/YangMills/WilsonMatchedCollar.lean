/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonRegionalMinimum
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

end Comparison

section Fiber

variable {Y X : Type*} [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (ν : Measure Y) (μ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

/-- Integrating the matched weight gives the actual trial weight times
the reference fiber partition divided by its value at that same trial. -/
theorem integral_trialMatchedWeight_fiber (A R : C(Y × X, ℝ))
    (hR : ∀ x, 0 < R x) (u₀ : X) :
    (∫ z, trialMatchedWeight A R hR
      ⟨fun z => (z.1, u₀), continuous_fst.prodMk continuous_const⟩ z ∂(ν.prod μ)) =
      ∫ y, A (y,u₀) * ((∫ x, R (y,x) ∂μ) / R (y,u₀)) ∂ν := by
  let P := trialMatchedWeight A R hR
    ⟨fun z => (z.1, u₀), continuous_fst.prodMk continuous_const⟩
  have hi := CompactTransferGap.IntegralKernel.integrable_continuous_fun (ν.prod μ) P.continuous
  change (∫ z, P z ∂(ν.prod μ)) = _
  rw [integral_prod _ hi]
  congr 1
  funext y
  change (∫ x, (A (y,u₀) / R (y,u₀)) * R (y,x) ∂μ) = _
  rw [integral_const_mul]
  ring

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

end Mettapedia.QuantumTheory.YangMills.WilsonMatchedCollar
