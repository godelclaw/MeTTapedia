import Mettapedia.QuantumTheory.YangMills.WilsonKineticResponse
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalSources
import Mettapedia.Analysis.ParametricMinimum

/-!
# Normalized physical-source entropy of the Wilson conditional law

The score, nonlinear Taylor remainder and localized inverse Hessian
control physical plaquette means about the moving stationary field.
The resulting source partition ratio retains the exact minimum shift,
at the fixed structural source calibration. All laws retain the actual
normalized kernel and Haar Jacobian. These are primitive regular-chart
estimates; generated interactions and the large-field complement remain
separate obligations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Topology ContDiff InnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalSourceEntropy
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedBlock SU2WilsonAveragedRooted
open SU2WilsonAveragedSmallFieldVariance SU2WilsonAveragedRegional
open SU2WilsonBlockIntegration SU2WilsonAveragedSmallFieldHessian SU2WilsonAveragedHessian
open SU2WilsonAveragedNormalizerHessian SU2WilsonAveragedClassical SU2WilsonAveragedCurvature
open WilsonConditionalKinetic WilsonConditionalCenter
open Mettapedia.ProbabilityTheory.LocalConvexity

open WilsonConditionalSources

/-- Absolute score remainders under the same actual sourced law. -/
theorem source_score_remainder_le (n : ℕ) {α β p t : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (ht0 : 0 ≤ t) (ht : t ≤ sourceRate)
    (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b C : Tangent n)
    (hb : ‖b‖ ≤ calibratedRadius) (hstat : fderiv ℝ (sourceHamiltonian n β α V T t) b=0) :
    (∫ X in Metric.closedBall 0 calibratedRadius,
      |fderiv ℝ (sourceHamiltonian n β α V T t) X C-
        fderiv ℝ (fderiv ℝ (sourceHamiltonian n β α V T t)) b (X-b) C| *
          Real.exp (-sourceHamiltonian n β α V T t X)) /
      (∫ X in Metric.closedBall 0 calibratedRadius,Real.exp (-sourceHamiltonian n β α V T t X)) ≤
        (4*WilsonConditionalThird.scoreRemainderBudget)*(∑ i : RootIndex n,‖C i‖) := by
  let H := sourceHamiltonian n β α V T t
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hβ
  have hH (X : Tangent n) (hX : ‖X‖ < (1/66:ℝ)) : ContDiffAt ℝ 3 H X :=
    contDiffAt_sourceHamiltonian_three n β α V T t X (fun i =>
      ((norm_le_pi_norm X i).trans hX.le).trans_lt (by linarith [Real.two_le_pi]))
  have hh := WilsonConditionalThird.chart_score_remainder_integral_le n H hH b C hb hstat
    (m := 2*WilsonConditionalFluctuations.fluctuationEntropy/β)
    (a := 2*β*WilsonConditionalThird.factorThirdBudget) (h := 2048*Real.exp 3)
    (div_nonneg (mul_nonneg (by norm_num) WilsonConditionalFluctuations.fluctuationEntropy_pos.le) hβ0.le)
    (mul_nonneg (mul_nonneg (by norm_num) hβ0.le) WilsonConditionalThird.factorThirdBudget_pos.le)
    (by positivity : 0 ≤ 2048*Real.exp 3)
    (fun S => (source_second_moment_le n hα4 hα8 hp hβ hlarge ht0 ht V hV T b hb hstat S).trans_eq (by ring))
    (fun X hX => by
      have hr := source_score_remainder_local n (by linarith only [hα4]) hα8 hβ ht0
        (ht.trans (sourceRate_le_half.trans (by norm_num))) V T b X C
        (fun i => ((norm_le_pi_norm b i).trans hb).trans (min_le_left _ _))
        (fun i => ((norm_le_pi_norm X i).trans hX).trans (min_le_left _ _))
      simpa only [H,hstat,_root_.zero_apply,sub_zero] using hr)
  have hcoef : ((2*WilsonConditionalFluctuations.fluctuationEntropy)/β)*
      (33*67*(2*β*WilsonConditionalThird.factorThirdBudget)+2048*Real.exp 3) ≤
        4*WilsonConditionalThird.scoreRemainderBudget := by
    have hfrac : 1/β ≤ (1:ℝ) := (div_le_one hβ0).mpr hβ
    have he : ((2*WilsonConditionalFluctuations.fluctuationEntropy)/β)*
        (33*67*(2*β*WilsonConditionalThird.factorThirdBudget)+2048*Real.exp 3) =
        4*WilsonConditionalFluctuations.fluctuationEntropy*(33*67*WilsonConditionalThird.factorThirdBudget)+
        (2*WilsonConditionalFluctuations.fluctuationEntropy*(2048*Real.exp 3))*(1/β) := by
      field_simp
      ring
    have hprod := mul_le_of_le_one_right
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) WilsonConditionalFluctuations.fluctuationEntropy_pos.le)
        (by positivity : 0 ≤ 2048*Real.exp 3)) hfrac
    rw [he]
    unfold WilsonConditionalThird.scoreRemainderBudget
    have hpos : 0 ≤ WilsonConditionalFluctuations.fluctuationEntropy*(2048*Real.exp 3) :=
      mul_nonneg WilsonConditionalFluctuations.fluctuationEntropy_pos.le (by positivity)
    nlinarith only [hprod,hpos]
  exact hh.trans (mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))

def sourceMeanScoreBudget : ℝ := WilsonConditionalFluctuations.boundaryScoreBudget+
  4*WilsonConditionalThird.scoreRemainderBudget
lemma sourceMeanScoreBudget_pos : 0 < sourceMeanScoreBudget := by
  unfold sourceMeanScoreBudget
  positivity [WilsonConditionalFluctuations.boundaryScoreBudget_pos,WilsonConditionalThird.scoreRemainderBudget_pos]

theorem source_linear_response_le (n : ℕ) {α β p t : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (ht0 : 0 ≤ t) (ht : t ≤ sourceRate)
    (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b C : Tangent n)
    (hb : ‖b‖ ≤ calibratedRadius/2) (hstat : fderiv ℝ (sourceHamiltonian n β α V T t) b=0) :
    |∫ X in Metric.closedBall 0 calibratedRadius,
      fderiv ℝ (fderiv ℝ (sourceHamiltonian n β α V T t)) b (X-b) C*
        Real.exp (-sourceHamiltonian n β α V T t X)| /
      (∫ X in Metric.closedBall 0 calibratedRadius,Real.exp (-sourceHamiltonian n β α V T t X)) ≤
        sourceMeanScoreBudget*(∑ i : RootIndex n,‖C i‖) := by
  have hH (X : Tangent n) (hX : ‖X‖ < (1/66:ℝ)) :
      ContDiffAt ℝ 1 (sourceHamiltonian n β α V T t) X :=
    (contDiffAt_sourceHamiltonian n β α V T t X (by norm_num : (0:ℝ) ≤ 1/66) le_rfl
      (fun i => (norm_le_pi_norm X i).trans hX.le)).of_le (by norm_num)
  have hs := source_normalized_score_le n hα4 hα8 hp hβ hlarge ht0 ht V hV T b hb hstat C
  have hr := source_score_remainder_le n hα4 hα8 hp hβ hlarge ht0 ht V hV T b C
    (hb.trans (div_le_self calibratedRadius_pos.le (by norm_num : (1:ℝ) ≤ 2))) hstat
  have hh := WilsonConditionalThird.chart_linear_response_le n (sourceHamiltonian n β α V T t)
    hH b C (source_chart_partition_pos n β α V T t) hs hr
  exact hh.trans_eq (by unfold sourceMeanScoreBudget;ring)

/-- A localized inverse of the true sourced Hessian, with a counting-sum
bound independent of the selected source size and the volume. -/
theorem source_local_inverse (n : ℕ) {α β p t : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (ht0 : 0 ≤ t) (ht : t ≤ sourceRate)
    (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ calibratedRadius) (o : RootIndex n) (u : Vector) (hu : ‖u‖ ≤ 1) :
    ∃ v : Tangent n,
      (∀ w : Tangent n,fderiv ℝ (fderiv ℝ (sourceHamiltonian n β α V T t)) B v w=β*⟪u,w o⟫_ℝ) ∧
      (∑ i : RootIndex n,‖v i‖) ≤ 2*WilsonConditionalResponse.inverseColumnBudget := by
  let D := fderiv ℝ (fderiv ℝ (sourceHamiltonian n β α V T t)) B
  let f : Tangent n →L[ℝ] ℝ := (β • innerSL ℝ u).comp (ContinuousLinearMap.proj o)
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hβ
  have hpos (v : Tangent n) (hv : v ≠ 0) : 0 < D v v :=
    lt_of_lt_of_le (mul_pos (div_pos (mul_pos hβ0 centerGap_pos) (by norm_num)) ((mass_pos_iff v).mpr hv))
      (sourceHamiltonian_hessian_lower n hα4 hα8 hp hβ hlarge ht0 ht V B v hB hV T)
  obtain ⟨v,hv⟩ := exists_bilinear_solve D hpos f
  have hsolve (w : Tangent n) : D v w=β*⟪u,w o⟫_ℝ := hv w
  refine ⟨v,hsolve,?_⟩
  have hgap := sourceHamiltonian_weighted_hessian n hα4 hα8 hp hβ hlarge ht0 ht V B v hB hV T
    (WilsonConditionalResponse.growingWeight n o) (fun i => (WilsonConditionalResponse.growingWeight_pos n o i).le)
    (WilsonConditionalResponse.growingWeight_oscillation n o)
  change (β*centerGap/4)*mass (scale (WilsonConditionalResponse.growingWeight n o) v) ≤
    D v (scale (fun i => (WilsonConditionalResponse.growingWeight n o i)^2) v) at hgap
  rw [hsolve] at hgap
  have hforce : (β*centerGap/4)*mass (scale (WilsonConditionalResponse.growingWeight n o) v) ≤ β*‖v o‖ := by
    apply hgap.trans
    simp only [Mettapedia.ProbabilityTheory.LocalConvexity.scale,WilsonConditionalResponse.growingWeight_self,one_pow,one_smul]
    exact mul_le_mul_of_nonneg_left ((real_inner_le_norm u (v o)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hu)) hβ0.le
  have hh := l1_le_of_weighted_coercivity (WilsonConditionalResponse.growingWeight n o)
    (WilsonConditionalResponse.growingWeight_pos n o) v o (WilsonConditionalResponse.growingWeight_self n o)
    (div_pos (mul_pos hβ0 centerGap_pos) (by norm_num)) hβ0.le centerWeightMass_pos.le
    (WilsonConditionalResponse.growingWeight_trace n o) hforce
  have he : β/(β*centerGap/4)=4/centerGap := by field_simp
  exact hh.trans_eq (by rw [he];unfold WilsonConditionalResponse.inverseColumnBudget;ring)

def sourceMeanBiasBudget : ℝ :=
  sourceMeanScoreBudget*(2*WilsonConditionalResponse.inverseColumnBudget)
lemma sourceMeanBiasBudget_pos : 0 < sourceMeanBiasBudget :=
  mul_pos sourceMeanScoreBudget_pos (mul_pos (by norm_num) WilsonConditionalResponse.inverseColumnBudget_pos)

lemma source_chart_displacement_integrable (n : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (b : Tangent n) :
    Integrable (fun X : Tangent n => X-b)
      ((volume.restrict (Metric.closedBall (0 : Tangent n) calibratedRadius)).tilted
        (fun X => -sourceHamiltonian n β α V T t X)) := by
  let μ := (volume.restrict (Metric.closedBall (0 : Tangent n) calibratedRadius)).tilted
    (fun X => -sourceHamiltonian n β α V T t X)
  have : IsProbabilityMeasure μ := source_chart_probability n β α V T t
  have hc : Continuous (fun X : Tangent n => X-b) := continuous_id.sub continuous_const
  apply (integrable_const (calibratedRadius+‖b‖) : Integrable
    (fun _ : Tangent n => calibratedRadius+‖b‖) μ).mono' hc.aestronglyMeasurable
  apply (tilted_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with X hX
  have hx : ‖X‖ ≤ calibratedRadius := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hX
  exact (norm_sub_le X b).trans (add_le_add hx le_rfl)

/-- The signed mean displacement is controlled under every physical
source in the fixed interval, about that source's own stationary center. -/
theorem source_mean_norm_le (n : ℕ) {α β p t : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (ht0 : 0 ≤ t) (ht : t ≤ sourceRate)
    (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b : Tangent n)
    (hb : ‖b‖ ≤ calibratedRadius/2) (hstat : fderiv ℝ (sourceHamiltonian n β α V T t) b=0) :
    ‖∫ X : Tangent n,X-b
      ∂((volume.restrict (Metric.closedBall 0 calibratedRadius)).tilted
        (fun X => -sourceHamiltonian n β α V T t X))‖ ≤ sourceMeanBiasBudget/β := by
  let H := sourceHamiltonian n β α V T t
  let K := Metric.closedBall (0 : Tangent n) calibratedRadius
  let μ := (volume.restrict K).tilted (fun X => -H X)
  let m : Tangent n := ∫ X,X-b ∂μ
  have hi : Integrable (fun X : Tangent n => X-b) μ := source_chart_displacement_integrable n β α V T t b
  have hZ := source_chart_partition_pos n β α V T t
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hβ
  have hbn (i : RootIndex n) : ‖b i‖ ≤ calibratedRadius :=
    ((norm_le_pi_norm b i).trans hb).trans (div_le_self calibratedRadius_pos.le (by norm_num : (1:ℝ) ≤ 2))
  have hroot (o : RootIndex n) (u : Vector) (hu : ‖u‖ ≤ 1) :
      |⟪u,m o⟫_ℝ| ≤ sourceMeanBiasBudget/β := by
    obtain ⟨v,hv,hvbound⟩ := source_local_inverse n hα4 hα8 hp hβ hlarge ht0 ht V hV T b hbn o u hu
    have hc := (contDiffAt_sourceHamiltonian n β α V T t b calibratedRadius_pos.le
      (min_le_left _ _) hbn).isSymmSndFDerivAt (by norm_num)
    have hpoint (X : Tangent n) : fderiv ℝ (fderiv ℝ H) b (X-b) v =
        β*⟪u,X o-b o⟫_ℝ := by rw [hc.eq,hv];rfl
    have hh := (source_linear_response_le n hα4 hα8 hp hβ hlarge ht0 ht V hV T b v hb hstat).trans
      (mul_le_mul_of_nonneg_left hvbound sourceMeanScoreBudget_pos.le)
    change |∫ X in K,fderiv ℝ (fderiv ℝ H) b (X-b) v*Real.exp (-H X)| /
      (∫ X in K,Real.exp (-H X)) ≤ sourceMeanScoreBudget*(2*WilsonConditionalResponse.inverseColumnBudget) at hh
    simp only [hpoint,mul_assoc,integral_const_mul,abs_mul,abs_of_pos hβ0,mul_div_assoc] at hh
    have hs : |∫ X in K,⟪u,X o-b o⟫_ℝ*Real.exp (-H X)| /
        (∫ X in K,Real.exp (-H X)) ≤ sourceMeanBiasBudget/β := by
      apply (le_div_iff₀ hβ0).mpr
      change _ ≤ sourceMeanScoreBudget*(2*WilsonConditionalResponse.inverseColumnBudget)
      nlinarith only [hh]
    let L : Tangent n →L[ℝ] ℝ := (innerSL ℝ u).comp (ContinuousLinearMap.proj o)
    have he : (∫ X,⟪u,X o-b o⟫_ℝ ∂μ)=⟪u,m o⟫_ℝ := by
      have h := L.integral_comp_comm hi
      exact h
    rw [←he,Mettapedia.ProbabilityTheory.LogConcave.integral_tilted_neg,abs_div,abs_of_pos hZ]
    exact hs
  change ‖m‖ ≤ sourceMeanBiasBudget/β
  apply (pi_norm_le_iff_of_nonneg (div_nonneg sourceMeanBiasBudget_pos.le hβ0.le)).mpr
  intro o
  by_cases hz : m o=0
  · simpa only [hz,norm_zero] using div_nonneg sourceMeanBiasBudget_pos.le hβ0.le
  · let u : Vector := ‖m o‖⁻¹ • m o
    have hu : ‖u‖ ≤ 1 := (norm_smul_inv_norm (𝕜 := ℝ) hz).le
    have hh := hroot o u hu
    have he : ⟪u,m o⟫_ℝ=‖m o‖ := by
      dsimp only [u]
      rw [real_inner_smul_left,real_inner_self_eq_norm_mul_norm,←mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz),one_mul]
    rwa [he,abs_norm] at hh

def sourcePlaquetteMeanBudget : ℝ := WilsonConditionalResponse.markMeanBudget
  sourceMeanBiasBudget (2*WilsonConditionalFluctuations.fluctuationEntropy)
lemma sourcePlaquetteMeanBudget_pos : 0 < sourcePlaquetteMeanBudget := by
  unfold sourcePlaquetteMeanBudget WilsonConditionalResponse.markMeanBudget
  positivity [sourceMeanBiasBudget_pos,WilsonConditionalFluctuations.fluctuationEntropy_pos]

/-- Any selected physical Wilson marks have a uniform beta-scaled mean
bias under the actual sourced law, about its actual stationary minimum. -/
theorem source_wilson_mark_mean_le (n : ℕ) {α β p t : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (ht0 : 0 ≤ t) (ht : t ≤ sourceRate)
    (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b : Tangent n)
    (hb : ‖b‖ ≤ calibratedRadius/2) (hstat : fderiv ℝ (sourceHamiltonian n β α V T t) b=0) :
    ∀ P : Finset (Plaquette 4 (doubleIndex n)),
      β*|(∫ X : Tangent n,(∑ q ∈ P,finePlaquetteMark n 0 V q X)
        ∂((volume.restrict (Metric.closedBall 0 calibratedRadius)).tilted
          (fun X => -sourceHamiltonian n β α V T t X)))-∑ q ∈ P,finePlaquetteMark n 0 V q b| ≤
            sourcePlaquetteMeanBudget*(P.card : ℝ) := by
  let H := sourceHamiltonian n β α V T t
  let K := Metric.closedBall (0 : Tangent n) calibratedRadius
  let μ := (volume.restrict K).tilted (fun X => -H X)
  have : IsProbabilityMeasure μ := source_chart_probability n β α V T t
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hβ
  have hK : IsCompact K := isCompact_closedBall _ _
  have hbn : ‖b‖ ≤ calibratedRadius := hb.trans (div_le_self calibratedRadius_pos.le (by norm_num : (1:ℝ) ≤ 2))
  have hmem : ∀ᵐ X ∂μ,∀ i,‖X i‖ ≤ 1 := by
    apply (tilted_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with X hX
    have hn : ‖X‖ ≤ calibratedRadius := by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hX
    intro i
    exact ((norm_le_pi_norm X i).trans hn).trans ((min_le_left _ _).trans (by norm_num))
  have hb66 (i : RootIndex n) : ‖b i‖ ≤ (1/66:ℝ) :=
    ((norm_le_pi_norm b i).trans hbn).trans (min_le_left _ _)
  have himark (q : Plaquette 4 (doubleIndex n)) :
      Integrable (fun X : Tangent n => finePlaquetteMark n 0 V q X) μ :=
    (Mettapedia.ProbabilityTheory.LogConcave.memLp_tilted_compact volume (fun X => -H X)
      _ (contDiff_finePlaquetteMark n 0 V q).continuous hK 1).integrable le_rfl
  have hiD (S : Finset (RootIndex n)) : Integrable (fun X => ∑ i ∈ S,‖X i-b i‖^2) μ :=
    (Mettapedia.ProbabilityTheory.LogConcave.memLp_tilted_compact volume (fun X => -H X)
      _ (by fun_prop) hK 1).integrable le_rfl
  have hMD (S : Finset (RootIndex n)) : (∫ X,∑ i ∈ S,‖X i-b i‖^2 ∂μ) ≤
      (2*WilsonConditionalFluctuations.fluctuationEntropy)*(S.card : ℝ)/β := by
    rw [Mettapedia.ProbabilityTheory.LogConcave.integral_tilted_neg]
    exact source_second_moment_le n hα4 hα8 hp hβ hlarge ht0 ht V hV T b hbn hstat S
  exact WilsonConditionalResponse.selected_wilson_mean_le n V μ b hβ0
    (mul_nonneg (by norm_num) WilsonConditionalFluctuations.fluctuationEntropy_pos.le) hb66 hmem
    (source_chart_displacement_integrable n β α V T t b) himark hiD hMD
    (source_mean_norm_le n hα4 hα8 hp hβ hlarge ht0 ht V hV T b hb hstat)

def chartPartition (n : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) : ℝ :=
  ∫ X : Tangent n in Metric.closedBall 0 calibratedRadius,Real.exp (-sourceHamiltonian n β α V T t X)

def chartMinimum (n : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) : ℝ :=
  sInf (sourceHamiltonian n β α V T t '' Metric.closedBall 0 calibratedRadius)

lemma chartMinimum_eq (n : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (b : Tangent n)
    (hb : b ∈ Metric.closedBall 0 calibratedRadius)
    (hmin : IsMinOn (sourceHamiltonian n β α V T t) (Metric.closedBall 0 calibratedRadius) b) :
    chartMinimum n β α V T t=sourceHamiltonian n β α V T t b := by
  apply IsLeast.csInf_eq
  refine ⟨mem_image_of_mem _ hb,?_⟩
  rintro y ⟨X,hX,rfl⟩
  exact hmin hX

lemma log_chartPartition_hasDerivAt (n : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) :
    HasDerivAt (fun u => Real.log (chartPartition n β α V T u))
      (β*∫ X : Tangent n,selectedEnergy n V T X
        ∂((volume.restrict (Metric.closedBall 0 calibratedRadius)).tilted
          (fun X => -sourceHamiltonian n β α V T t X))) t := by
  let H := hamiltonian n β α V
  let K := Metric.closedBall (0 : Tangent n) calibratedRadius
  let E (X : Tangent n) := β*selectedEnergy n V T X
  have hH (X : Tangent n) (hX : ‖X‖ < (1/66:ℝ)) : ContDiffAt ℝ 1 H X :=
    (contDiffAt_hamiltonian n β α V X (by norm_num : (0:ℝ) ≤ 1/66) le_rfl
      (fun i => (norm_le_pi_norm X i).trans hX.le)).of_le (by norm_num)
  obtain ⟨J,hJ,hJe⟩ := Mettapedia.ProbabilityTheory.LogConcave.exists_contDiff_extension_ball H
    (r := (calibratedRadius+1/66)/2) (R := 1/66)
    (by linarith only [calibratedRadius_pos])
    (by linarith only [WilsonConditionalFluctuations.calibratedRadius_lt_smoothRadius]) hH
  have he (X : Tangent n) (hX : X ∈ K) : J X=H X := by
    have hn : ‖X‖ ≤ calibratedRadius := by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hX
    exact (hJe X (hn.trans_lt (by linarith only [WilsonConditionalFluctuations.calibratedRadius_lt_smoothRadius]))).self_of_nhds
  have hE : ContDiff ℝ 1 E := contDiff_const.mul ((contDiff_selectedEnergy n V T).of_le (by simp))
  have hK : IsCompact K := isCompact_closedBall _ _
  have hZe (u : ℝ) : chartPartition n β α V T u=∫ X in K,Real.exp (-J X+u*E X) := by
    apply setIntegral_congr_fun hK.measurableSet
    intro X hX
    dsimp only
    rw [he X hX]
    congr 1
    unfold sourceHamiltonian E H
    ring
  have hd := Mettapedia.ProbabilityTheory.CompactGibbsLocalization.hasDerivAt_compact_source K hK J E hJ hE t
  have hd' : HasDerivAt (chartPartition n β α V T)
      (∫ X in K,E X*Real.exp (-J X+t*E X)) t := by
    simpa only [funext hZe] using hd
  have hlog := hd'.log (source_chart_partition_pos n β α V T t).ne'
  have hcoef : (∫ X in K,E X*Real.exp (-J X+t*E X))/(chartPartition n β α V T t) =
      β*(∫ X : Tangent n,selectedEnergy n V T X
        ∂((volume.restrict K).tilted (fun X => -sourceHamiltonian n β α V T t X))) := by
    rw [Mettapedia.ProbabilityTheory.LogConcave.integral_tilted_neg,←mul_div_assoc]
    change (∫ X in K,E X*Real.exp (-J X+t*E X))/(chartPartition n β α V T t) =
      (β*(∫ X in K,selectedEnergy n V T X*Real.exp (-sourceHamiltonian n β α V T t X)))/
        (chartPartition n β α V T t)
    congr 1
    rw [←integral_const_mul]
    apply setIntegral_congr_fun hK.measurableSet
    intro X hX
    dsimp only
    rw [he X hX]
    have heExp : -H X+t*E X= -sourceHamiltonian n β α V T t X := by unfold H E sourceHamiltonian;ring
    rw [heExp]
    dsimp only [E]
    ring
  rwa [hcoef] at hlog

/-- The normalized regular-chart source entropy, with the exact movement
of the actual minimum retained. Constants precede the volume, background
and selected plaquettes. This does not reconstruct the chart complement. -/
theorem abs_log_partition_add_minimum_sub_le (p : ℝ) (hp : 0 ≤ p) {β α σ : ℝ}
    (hβ : sourceCenterThreshold p ≤ β) (hα4 : 4 ≤ α) (hα8 : α ≤ 8)
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ sourceRate) (n : ℕ) (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    |Real.log (chartPartition n β α V T σ)-Real.log (chartPartition n β α V T 0)-
      (chartMinimum n β α V T 0-chartMinimum n β α V T σ)| ≤
        sourcePlaquetteMeanBudget*σ*(T.card : ℝ) := by
  let I := Icc (0:ℝ) sourceRate
  let K := Metric.closedBall (0 : Tangent n) calibratedRadius
  have hβbase : centerThreshold p ≤ β := (le_max_left _ _).trans hβ
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβbase
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hβ1
  have hlarge : thermalThreshold 4 p ≤ β :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hβbase)
  have hex (u : ℝ) : ∃ b : Tangent n,u ∈ I →
      ‖b‖ ≤ calibratedRadius/2 ∧ fderiv ℝ (sourceHamiltonian n β α V T u) b=0 ∧
        IsMinOn (sourceHamiltonian n β α V T u) K b := by
    by_cases hu : u ∈ I
    · obtain ⟨b,_hb,hb2,hstat,hmin⟩ := exists_source_center p hp hβ hα4 hα8 hu.1 hu.2 n V hV T
      refine ⟨b,fun _ => ⟨?_,hstat,hmin⟩⟩
      exact (pi_norm_le_iff_of_nonneg (div_nonneg calibratedRadius_pos.le (by norm_num : (0:ℝ) ≤ 2))).mpr hb2
    · exact ⟨0,fun h => False.elim (hu h)⟩
  choose b hb using hex
  have hbn (u : ℝ) (hu : u ∈ I) : ‖b u‖ ≤ calibratedRadius :=
    (hb u hu).1.trans (div_le_self calibratedRadius_pos.le (by norm_num : (1:ℝ) ≤ 2))
  have hmem (u : ℝ) (hu : u ∈ I) : b u ∈ K := by
    simpa only [K,Metric.mem_closedBall,dist_zero_right] using hbn u hu
  have hC : 0 ≤ 48*(T.card : ℝ)/centerGap := by positivity [centerGap_pos]
  have hLip : LipschitzOnWith ⟨48*(T.card : ℝ)/centerGap,hC⟩ b I := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    have hh := source_centers_lipschitz n hα4 hα8 hp hβ1 hlarge hv.1 hv.2 V hV T
      (b v) (b u) (hbn v hv) (hbn u hu) (hb v hv).2.1 (hb u hu).2.1
    change dist (b u) (b v) ≤ (48*(T.card : ℝ)/centerGap)*dist u v
    simpa only [dist_eq_norm,Real.norm_eq_abs] using hh
  have hbc : ContinuousOn b I := hLip.continuousOn
  let H := hamiltonian n β α V
  let E (X : Tangent n) := β*selectedEnergy n V T X
  let M (u : ℝ) := sourceHamiltonian n β α V T u (b u)
  let f (u : ℝ) := Real.log (chartPartition n β α V T u)+M u
  let d (u : ℝ) := β*((∫ X : Tangent n,selectedEnergy n V T X
    ∂((volume.restrict K).tilted (fun X => -sourceHamiltonian n β α V T u X)))-selectedEnergy n V T (b u))
  have hEc : ContinuousOn (fun u => E (b u)) I :=
    (continuous_const.mul (contDiff_selectedEnergy n V T).continuous).comp_continuousOn hbc
  have hMd (u : ℝ) (hu : u ∈ I) : HasDerivWithinAt M (-E (b u)) I u := by
    have hh := Mettapedia.Analysis.ParametricMinimum.hasDerivWithinAt_minimum H E K b I u hu hmem
      (fun v hv => by
        have he : (fun z => H z-v*E z)=sourceHamiltonian n β α V T v := by
          funext z
          unfold H E sourceHamiltonian
          ring
        rw [he]
        exact (hb v hv).2.2)
      (hEc u hu)
    simpa only [M,H,E,sourceHamiltonian,mul_assoc] using hh
  have hfd (u : ℝ) (hu : u ∈ I) : HasDerivWithinAt f (d u) I u := by
    have hh := (log_chartPartition_hasDerivAt n β α V T u).hasDerivWithinAt.add (hMd u hu)
    change HasDerivWithinAt (fun v => Real.log (chartPartition n β α V T v)+M v) (d u) I u
    have he : d u=(β*∫ X : Tangent n,selectedEnergy n V T X
        ∂((volume.restrict K).tilted (fun X => -sourceHamiltonian n β α V T u X)))+(-E (b u)) := by
      dsimp only [d,E]
      ring
    rw [he]
    exact hh
  have hdb (u : ℝ) (hu : u ∈ I) : |d u| ≤ sourcePlaquetteMeanBudget*(T.card : ℝ) := by
    have hh := source_wilson_mark_mean_le n hα4 hα8 hp hβ1 hlarge hu.1 hu.2 V hV T
      (b u) (hb u hu).1 (hb u hu).2.1 T
    simpa only [d,selectedEnergy,abs_mul,abs_of_pos hβ0] using hh
  have hfc : ContinuousOn f I := fun u hu => (hfd u hu).continuousWithinAt
  have hAt (u : ℝ) (hu : u ∈ interior I) : HasDerivAt f (d u) u :=
    (hfd u (interior_subset hu)).hasDerivAt (mem_interior_iff_mem_nhds.mp hu)
  have hzero : (0:ℝ) ∈ I := ⟨le_rfl,sourceRate_pos.le⟩
  have hsigma : σ ∈ I := ⟨hσ0,hσ⟩
  have hup := (convex_Icc (0:ℝ) sourceRate).image_sub_le_mul_sub_of_deriv_le hfc
    (fun u hu => (hAt u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => by rw [(hAt u hu).deriv];exact (abs_le.mp (hdb u (interior_subset hu))).2)
    0 hzero σ hsigma hσ0
  have hdown := (convex_Icc (0:ℝ) sourceRate).image_sub_le_mul_sub_of_deriv_le
    (C := sourcePlaquetteMeanBudget*(T.card : ℝ)) hfc.neg
    (fun u hu => (hAt u hu).neg.differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [(hAt u hu).neg.deriv]
      have hh := (abs_le.mp (hdb u (interior_subset hu))).1
      linarith only [hh])
    0 hzero σ hsigma hσ0
  have hm0 := chartMinimum_eq n β α V T 0 (b 0) (hmem 0 hzero) (hb 0 hzero).2.2
  have hmσ := chartMinimum_eq n β α V T σ (b σ) (hmem σ hsigma) (hb σ hsigma).2.2
  have he : Real.log (chartPartition n β α V T σ)-Real.log (chartPartition n β α V T 0)-
      (chartMinimum n β α V T 0-chartMinimum n β α V T σ)=f σ-f 0 := by
    rw [hm0,hmσ]
    dsimp only [f,M]
    ring
  rw [he]
  simp only [Pi.neg_apply,sub_zero] at hup hdown
  apply abs_le.mpr
  constructor <;> nlinarith only [hup,hdown]

private lemma one_le_volumeBound_four {a : ℝ} (ha : 0 < a) : 1 ≤ exponentialVolumeBound 4 a := by
  have hx : 0 < 1-Real.exp (-(a/4)) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos ha (by norm_num))))
  have hi : 1 ≤ (1-Real.exp (-(a/4)))⁻¹ := by
    rw [←one_div]
    apply (le_div_iff₀ hx).mpr
    linarith only [Real.exp_pos (-(a/4))]
  have hp : (1:ℝ) ≤ (2*(1-Real.exp (-(a/4)))⁻¹)^4 :=
    one_le_pow₀ (by linarith only [hi])
  unfold exponentialVolumeBound
  norm_num only [Nat.cast_ofNat]
  linarith only [hp]

private lemma classical_coercivity_le_one : SU2WilsonAveragedStability.localHistoryCoercivity 4 ≤ 1 := by
  have hvol := one_le_volumeBound_four (by norm_num : (0:ℝ)<1)
  have he : (1:ℝ) ≤ Real.exp 140 := Real.one_le_exp_iff.mpr (by norm_num)
  have hO : (1:ℝ) ≤ SU2WilsonAveragedStability.localHistoryOverlap := by
    unfold SU2WilsonAveragedStability.localHistoryOverlap
    simpa only [one_mul] using mul_le_mul he hvol zero_le_one (Real.exp_pos _).le
  have hR : SU2WilsonAveragedStability.localHistoryRadius ≤ 1 := by
    norm_num [SU2WilsonAveragedStability.localHistoryRadius]
  have hS : 0 ≤ SU2WilsonAveragedStability.localHistorySoft := by
    norm_num [SU2WilsonAveragedStability.localHistorySoft,SU2WilsonAveragedStability.localHistoryYoung]
  have hd : (192:ℝ) ≤ 48*SU2WilsonAveragedStability.localHistoryOverlap*
      (4+SU2WilsonAveragedStability.localHistorySoft) := by
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left hO (by norm_num : (0:ℝ) ≤ 48))
      (le_add_of_nonneg_right hS : (4:ℝ) ≤ 4+SU2WilsonAveragedStability.localHistorySoft)
      (by norm_num : (0:ℝ) ≤ 4) (by positivity [SU2WilsonAveragedStability.localHistoryOverlap_pos])
    norm_num only [mul_one] at hh
    exact hh
  unfold SU2WilsonAveragedStability.localHistoryCoercivity
  apply (div_le_one (lt_of_lt_of_le (by norm_num : (0:ℝ)<192) hd)).mpr
  nlinarith only [hd,hR]

private lemma frozen_sourceRate_upper : WilsonKineticResponse.sourceRate ≤ 1/102400000000 := by
  have hvol := one_le_volumeBound_four (div_pos WilsonKineticReference.factorDecayRate_pos (by norm_num : (0:ℝ)<2))
  have hK : (80000:ℝ) ≤ WilsonKineticResponse.kernelBudget := by
    unfold WilsonKineticResponse.kernelBudget
    nlinarith only [hvol]
  have hE : (6400000000:ℝ) ≤ WilsonKineticResponse.energyUpper := by
    unfold WilsonKineticResponse.energyUpper
    have hr := WilsonKineticReference.wilsonReserve_pos
    nlinarith only [hK,hr]
  have hm := mul_le_mul_of_nonneg_left hE WilsonKineticResponse.sourceRate_pos.le
  have hu := WilsonKineticResponse.sourceRate_mul_upper.trans
    (div_le_div_of_nonneg_right classical_coercivity_le_one (by norm_num : (0:ℝ) ≤ 16))
  nlinarith only [hm,hu]

private lemma conditional_sourceRate_lower : (1:ℝ)/100000000000 ≤ WilsonConditionalSources.sourceRate := by
  have hden : 0 < Real.pi^2*65544 := by positivity [Real.pi_pos]
  have he : centerGap=1/(Real.pi^2*65544) := by
    norm_num [centerGap,kineticRate]
    ring
  have hg0 : (1:ℝ)/1048704 ≤ centerGap := by
    rw [he]
    apply (le_div_iff₀ hden).mpr
    have hp := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
    norm_num only [show (4:ℝ)^2=16 by norm_num] at hp
    nlinarith only [hp]
  have hg1 : centerGap ≤ 1 := by
    rw [he]
    apply (div_le_one hden).mpr
    have hp := Real.two_le_pi
    nlinarith only [hp]
  have hC : sourceCurvatureBudget ≤ 9649 := by
    unfold sourceCurvatureBudget
    linarith only [centerRate_budget,hg1]
  unfold WilsonConditionalSources.sourceRate
  apply le_min (by norm_num)
  apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<4) sourceCurvatureBudget_pos)).mpr
  nlinarith only [hC,hg0]

/-- The existing structural source rate lies in the proved chart interval. -/
lemma frozen_sourceRate_le : WilsonKineticResponse.sourceRate ≤ WilsonConditionalSources.sourceRate :=
  frozen_sourceRate_upper.trans ((by norm_num : (1:ℝ)/102400000000 ≤ 1/100000000000).trans conditional_sourceRate_lower)

def conditionalSourceEntropyBudget : ℝ := sourcePlaquetteMeanBudget*WilsonKineticResponse.sourceRate
attribute [local irreducible] WilsonKineticResponse.sourceRate in
lemma conditionalSourceEntropyBudget_pos : 0 < conditionalSourceEntropyBudget :=
  mul_pos sourcePlaquetteMeanBudget_pos WilsonKineticResponse.sourceRate_pos

/-- The physical-source chart comparison at the fixed structural
calibration. The minimum shift is exact; generated interactions and the
large-field complement are not supplied by this primitive theorem. -/
theorem calibrated_chart_source_entropy (p : ℝ) (hp : 0 ≤ p) {β α : ℝ}
    (hβ : sourceCenterThreshold p ≤ β) (hα4 : 4 ≤ α) (hα8 : α ≤ 8)
    (n : ℕ) (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    |Real.log (chartPartition n β α V T WilsonKineticResponse.sourceRate)-
      Real.log (chartPartition n β α V T 0)-
      (chartMinimum n β α V T 0-chartMinimum n β α V T WilsonKineticResponse.sourceRate)| ≤
        conditionalSourceEntropyBudget*(T.card : ℝ) :=
  abs_log_partition_add_minimum_sub_le p hp hβ hα4 hα8 WilsonKineticResponse.sourceRate_pos.le
    frozen_sourceRate_le n V hV T

end Mettapedia.QuantumTheory.YangMills.WilsonConditionalSourceEntropy
