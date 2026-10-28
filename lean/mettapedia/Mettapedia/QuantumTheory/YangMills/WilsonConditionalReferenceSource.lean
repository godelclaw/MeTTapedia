import Mettapedia.QuantumTheory.YangMills.WilsonConditionalReference

/-!
# Conditional minima and fluctuations under the fixed reference source

The selected positive kinetic reference is evaluated on the actual
rooted SU(2) field. Its source-dependent minimum, normalization and local
moments use the same normalized kernel and Haar Jacobian as the primitive
Wilson conditional law. Spatial rates and constants are fixed before
volume, reference depth, source anchors and retained backgrounds.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonConditionalReferenceSource
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedBlock SU2WilsonAveragedRooted
open SU2WilsonAveragedSmallFieldVariance SU2WilsonAveragedRegional
open SU2WilsonBlockIntegration SU2WilsonAveragedSmallFieldHessian SU2WilsonAveragedHessian
open SU2WilsonAveragedNormalizerHessian SU2WilsonAveragedClassical SU2WilsonAveragedCurvature
open WilsonConditionalKinetic WilsonConditionalCenter WilsonKineticReference WilsonConditionalReference
open Mettapedia.ProbabilityTheory.LocalConvexity

def spatialRate : ℝ := min centerRate (factorDecayRate/256)
lemma spatialRate_pos : 0<spatialRate := lt_min centerRate_pos (div_pos factorDecayRate_pos (by norm_num))
lemma spatialRate_le_center : |spatialRate|≤centerRate := by
  rw [abs_of_pos spatialRate_pos]
  exact min_le_left _ _
lemma spatialRate_le_decay : |spatialRate|≤factorDecayRate/256 := by
  rw [abs_of_pos spatialRate_pos]
  exact min_le_right _ _

def weight (n : ℕ) (o i : RootIndex n) : ℝ := referenceWeight spatialRate n o i

def weightMass : ℝ := 49*exponentialVolumeBound 4 (2*spatialRate)
lemma weightMass_pos : 0<weightMass := by
  unfold weightMass exponentialVolumeBound
  have he : Real.exp (-(2*spatialRate/(4:ℝ)))<1 :=
    Real.exp_lt_one_iff.mpr (by linarith only [spatialRate_pos])
  have hd : 0<1-Real.exp (-(2*spatialRate/(4:ℝ))) := sub_pos.mpr he
  positivity
lemma weight_pos (n : ℕ) (o i : RootIndex n) : 0<weight n o i := Real.exp_pos _
lemma weight_le_one (n : ℕ) (o i : RootIndex n) : weight n o i≤1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr spatialRate_pos.le) dist_nonneg)
lemma weight_self (n : ℕ) (o : RootIndex n) : weight n o o=1 := by
  simp only [weight,referenceWeight,localWeight,dist_self,mul_zero,Real.exp_zero]
lemma weight_mass_le (n : ℕ) (o : RootIndex n) : (∑ i,(weight n o i)^2)≤weightMass := by
  have he (i : RootIndex n) : (weight n o i)^2=
      Real.exp (-(2*spatialRate)*dist (SU2WilsonAveragedResolvent.origin n 0 o) (SU2WilsonAveragedResolvent.origin n 0 i)) := by
    rw [weight,referenceWeight,localWeight,sq,←Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  exact root_weight_sum n o (mul_pos (by norm_num) spatialRate_pos)

lemma weighted_hessian (n j : ℕ) {α β p t : ℝ}
    (hα4 : 4≤α) (hα8 : α≤8) (hp : 0≤p) (hβ : 1≤β)
    (hlarge : thermalThreshold 4 p≤β) (ht0 : 0≤t) (ht : t≤WilsonKineticResponse.sourceRate)
    (V : Field n) (B A : Tangent n) (hB : ∀ i,‖B i‖≤calibratedRadius)
    (hV : ∀ q : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (o : RootIndex n) :
    (β*centerGap/4)*mass (scale (weight n o) A)≤
      fderiv ℝ (fderiv ℝ (referenceSourceHamiltonian n j β α V T t)) B A
        (scale (fun i => (weight n o i)^2) A) :=
  referenceSourceHamiltonian_weighted_hessian n j hα4 hα8 hp hβ hlarge ht0 ht
    spatialRate_le_center spatialRate_le_decay V B A hB hV T o

def sourceCenterConstant : ℝ := (144/centerGap)*Real.sqrt weightMass
lemma sourceCenterConstant_pos : 0<sourceCenterConstant :=
  mul_pos (div_pos (by norm_num) centerGap_pos) (Real.sqrt_pos.mpr weightMass_pos)

def sourceCenterThreshold (p : ℝ) : ℝ :=
  max 1 (max (thermalThreshold 4 p) ((2*sourceCenterConstant*p/calibratedRadius)^2))

lemma sourceCenterThreshold_margin {p β : ℝ} (hp : 0 ≤ p) (hβ : sourceCenterThreshold p ≤ β) :
    sourceCenterConstant * (p / Real.sqrt β) ≤ calibratedRadius / 2 := by
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hβ0 : 0 < β := by linarith
  have hCpos := sourceCenterConstant_pos
  have hrpos := calibratedRadius_pos
  have hs : (2 * sourceCenterConstant * p / calibratedRadius) ^ 2 ≤ β :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
  have hroot : 2 * sourceCenterConstant * p / calibratedRadius ≤ Real.sqrt β :=
    (Real.le_sqrt (by positivity) hβ0.le).mpr hs
  have hh := (div_le_iff₀ calibratedRadius_pos).mp hroot
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  calc
    _ = (2 * sourceCenterConstant * p) / Real.sqrt β := by ring
    _ ≤ calibratedRadius :=
      (div_le_iff₀ (Real.sqrt_pos.mpr hβ0)).mpr (by nlinarith only [hh])


theorem source_chart_minimum_bound (n j : ℕ) {α β p t : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (ht0 : 0 ≤ t) (ht : t ≤ WilsonKineticResponse.sourceRate)
    (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : Tangent n)
    (hB : B ∈ Metric.closedBall 0 calibratedRadius)
    (hmin : IsMinOn (referenceSourceHamiltonian n j β α V T t) (Metric.closedBall 0 calibratedRadius) B)
    (o : RootIndex n) : ‖B o‖ ≤ sourceCenterConstant*(p/Real.sqrt β) := by
  let H := referenceSourceHamiltonian n j β α V T t
  have hβ0 : 0 < β := by linarith only [hβ]
  have hθ : 0 ≤ p/Real.sqrt β := div_nonneg hp (Real.sqrt_nonneg _)
  have hBB (i : RootIndex n) : ‖B i‖ ≤ calibratedRadius :=
    (norm_le_pi_norm B i).trans (by simpa only [Metric.mem_closedBall,dist_zero_right] using hB)
  have htB (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (i : RootIndex n) :
      ‖(u • B) i‖ ≤ calibratedRadius := by
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans (hBB i)
  have hw (i : RootIndex n) : 0 ≤ weight n o i := (Real.exp_pos _).le
  have hw1 (i : RootIndex n) : weight n o i ≤ 1 :=
    weight_le_one n o i
  have hgrad := weighted_gradient_lower H (weight n o) B
    (fun u hu => contDiffAt_referenceSourceHamiltonian n j β α V T t (u • B) calibratedRadius_pos.le
      (min_le_left _ _) (htB u hu))
    (fun u hu => weighted_hessian n j hα4 hα8 hp hβ hlarge ht0 ht V (u • B) B (htB u hu) hV T o)
  have hforce : |fderiv ℝ H 0 (scale (fun i => (weight n o i)^2) B)| ≤
      (36*β*(p/Real.sqrt β))*∑ i,(weight n o i)^2*‖B i‖ := by
    have hh := referenceSourceHamiltonian_force_bound n j hβ0.le (by linarith only [hα4]) ht0 ht hθ V hV T
      (scale (fun i => (weight n o i)^2) B)
    simpa only [Mettapedia.ProbabilityTheory.LocalConvexity.scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (weight n o _))] using hh
  have hstat := weighted_stationary_of_isMinOn_closedBall H (weight n o) B
    calibratedRadius_pos.le hw hw1 hB hmin
    ((contDiffAt_referenceSourceHamiltonian n j β α V T t B calibratedRadius_pos.le
      (min_le_left _ _) hBB).differentiableAt (by norm_num))
  have hm := mass_le_of_weighted_stationary H (weight n o) B
    (div_pos (mul_pos hβ0 centerGap_pos) (by norm_num : (0:ℝ)<4)) hw hgrad hforce hstat
  have hsingle : ‖B o‖^2 ≤ mass (scale (weight n o) B) := by
    have hh := single_le_sum (fun i (_ : i ∈ (univ : Finset (RootIndex n))) =>
      sq_nonneg ‖scale (weight n o) B i‖) (mem_univ o)
    simpa only [mass,scale,weight_self,one_smul] using hh
  have hlo := mul_le_mul_of_nonneg_left hsingle (sq_nonneg (β*centerGap/4))
  have hhi := mul_le_mul_of_nonneg_left (weight_mass_le n o)
    (sq_nonneg (36*β*(p/Real.sqrt β)))
  have hb : (β*centerGap/4)^2*‖B o‖^2 ≤ (36*β*(p/Real.sqrt β))^2*weightMass :=
    hlo.trans (hm.trans hhi)
  have hcancel : centerGap^2*‖B o‖^2 ≤ (144*(p/Real.sqrt β))^2*weightMass := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hβ0)).mp
    nlinarith only [hb]
  have hC : (centerGap*(sourceCenterConstant*(p/Real.sqrt β)))^2 =
      (144*(p/Real.sqrt β))^2*weightMass := by
    unfold sourceCenterConstant
    field_simp [centerGap_pos.ne']
    rw [Real.sq_sqrt weightMass_pos.le]
    ring
  have hh : (centerGap*‖B o‖)^2 ≤ (centerGap*(sourceCenterConstant*(p/Real.sqrt β)))^2 := by
    rw [hC,mul_pow]
    exact hcancel
  have hh' := (sq_le_sq₀ (mul_nonneg centerGap_pos.le (norm_nonneg _))
    (mul_nonneg centerGap_pos.le (mul_nonneg sourceCenterConstant_pos.le hθ))).mp hh
  exact (mul_le_mul_iff_right₀ centerGap_pos).mp hh'

/-- A genuine minimizing stationary field for every source in the fixed
interval. No equality of the sourced and unsourced minima is asserted. -/
theorem exists_source_center (p : ℝ) (hp : 0 ≤ p) {β α t : ℝ}
    (hβ : sourceCenterThreshold p ≤ β) (hα4 : 4 ≤ α) (hα8 : α ≤ 8)
    (ht0 : 0 ≤ t) (ht : t ≤ WilsonKineticResponse.sourceRate) (n j : ℕ) (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    ∃ b : Tangent n,
      (∀ i,‖b i‖ ≤ sourceCenterConstant*(p/Real.sqrt β)) ∧
      (∀ i,‖b i‖ ≤ calibratedRadius/2) ∧
      fderiv ℝ (referenceSourceHamiltonian n j β α V T t) b=0 ∧
      IsMinOn (referenceSourceHamiltonian n j β α V T t) (Metric.closedBall 0 calibratedRadius) b := by
  have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
  have hlarge : thermalThreshold 4 p ≤ β :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hc : ContinuousOn (referenceSourceHamiltonian n j β α V T t) (Metric.closedBall 0 calibratedRadius) := by
    intro B hB
    apply (contDiffAt_referenceSourceHamiltonian n j β α V T t B calibratedRadius_pos.le (min_le_left _ _) ?_).continuousAt.continuousWithinAt
    intro i
    exact (norm_le_pi_norm B i).trans (by simpa only [Metric.mem_closedBall,dist_zero_right] using hB)
  obtain ⟨B,hB,hmin⟩ := (isCompact_closedBall (0 : Tangent n) calibratedRadius).exists_isMinOn
    ⟨0,by simpa only [Metric.mem_closedBall,dist_self] using calibratedRadius_pos.le⟩ hc
  have hb (i : RootIndex n) := source_chart_minimum_bound n j hα4 hα8 hp hβ1 hlarge ht0 ht V hV T B hB hmin i
  have hb2 (i : RootIndex n) : ‖B i‖ ≤ calibratedRadius/2 :=
    (hb i).trans (sourceCenterThreshold_margin hp hβ)
  have hn : ‖B‖ < calibratedRadius :=
    ((pi_norm_le_iff_of_nonneg (div_nonneg calibratedRadius_pos.le (by norm_num : (0:ℝ) ≤ 2))).mpr hb2).trans_lt
      (by linarith only [calibratedRadius_pos])
  have hnhds : Metric.closedBall (0 : Tangent n) calibratedRadius ∈ 𝓝 B :=
    mem_of_superset (Metric.isOpen_ball.mem_nhds (by simpa only [Metric.mem_ball,dist_zero_right] using hn))
      Metric.ball_subset_closedBall
  exact ⟨B,hb,hb2,(hmin.isLocalMin hnhds).fderiv_eq_zero,hmin⟩

lemma source_chart_probability (n j : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) :
    IsProbabilityMeasure ((volume.restrict (Metric.closedBall (0 : Tangent n) calibratedRadius)).tilted
      (fun X => -referenceSourceHamiltonian n j β α V T t X)) := by
  rw [Mettapedia.ProbabilityTheory.LogConcave.volume_restrict_closedBall_eq_ball _ calibratedRadius_pos.ne']
  apply Mettapedia.ProbabilityTheory.LogConcave.ball_tilted_probability _ calibratedRadius_pos
  intro X hX
  apply (contDiffAt_referenceSourceHamiltonian n j β α V T t X calibratedRadius_pos.le (min_le_left _ _) ?_).continuousAt.continuousWithinAt
  intro i
  exact (norm_le_pi_norm X i).trans (by simpa only [Metric.mem_closedBall,dist_zero_right] using hX)

lemma source_chart_partition_pos (n j : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) :
    0 < ∫ X in Metric.closedBall (0 : Tangent n) calibratedRadius,
      Real.exp (-referenceSourceHamiltonian n j β α V T t X) := by
  have := source_chart_probability n j β α V T t
  exact Mettapedia.ProbabilityTheory.LogConcave.integral_exp_pos_of_tilted_probability _
    (fun X => -referenceSourceHamiltonian n j β α V T t X)

lemma source_centered_radial_nonneg (n j : ℕ) {α β p t : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (ht0 : 0 ≤ t) (ht : t ≤ WilsonKineticResponse.sourceRate)
    (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b A : Tangent n)
    (hb : ‖b‖ ≤ calibratedRadius) (hA : ‖A‖ ≤ calibratedRadius)
    (hstation : fderiv ℝ (referenceSourceHamiltonian n j β α V T t) b=0) (o : RootIndex n) :
    0 ≤ fderiv ℝ (referenceSourceHamiltonian n j β α V T t) A
      (scale (fun i => (weight n o i)^2) (A-b)) := by
  have hseg (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (i : RootIndex n) :
      ‖(b+u • (A-b)) i‖ ≤ calibratedRadius :=
    Mettapedia.ProbabilityTheory.LogConcave.norm_affine_segment_le
      ((norm_le_pi_norm b i).trans hb) ((norm_le_pi_norm A i).trans hA) hu
  have hh := weighted_gradient_lower_from (referenceSourceHamiltonian n j β α V T t) (weight n o) b (A-b)
    (fun u hu => contDiffAt_referenceSourceHamiltonian n j β α V T t _ calibratedRadius_pos.le
      (min_le_left _ _) (hseg u hu))
    (fun u hu => weighted_hessian n j hα4 hα8 hp hβ hlarge ht0 ht V _ (A-b) (hseg u hu) hV T o)
  rw [add_sub_cancel,hstation] at hh
  simp only [_root_.zero_apply,sub_zero] at hh
  exact (mul_nonneg (div_nonneg (mul_nonneg (by linarith only [hβ]) centerGap_pos.le) (by norm_num))
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).trans hh

/-- Selected second moments under the actual sourced normalization. The
same constants work for every selected physical source and every test set. -/

def fluctuationEntropy : ℝ := 72*weightMass/centerGap
lemma fluctuationEntropy_pos : 0<fluctuationEntropy :=
  div_pos (mul_pos (by norm_num) weightMass_pos) centerGap_pos

def boundaryScoreBudget : ℝ := 6*weightMass/calibratedRadius
lemma boundaryScoreBudget_pos : 0<boundaryScoreBudget :=
  div_pos (mul_pos (by norm_num) weightMass_pos) calibratedRadius_pos

theorem source_second_moment_le (n j : ℕ) {α β p t : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (ht0 : 0 ≤ t) (ht : t ≤ WilsonKineticResponse.sourceRate)
    (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b : Tangent n)
    (hb : ‖b‖ ≤ calibratedRadius) (hstation : fderiv ℝ (referenceSourceHamiltonian n j β α V T t) b=0)
    (S : Finset (RootIndex n)) :
    (∫ X in Metric.closedBall 0 calibratedRadius,
      (∑ i ∈ S,‖X i-b i‖^2)*Real.exp (-referenceSourceHamiltonian n j β α V T t X)) /
      (∫ X in Metric.closedBall 0 calibratedRadius,Real.exp (-referenceSourceHamiltonian n j β α V T t X)) ≤
        (fluctuationEntropy)*(S.card : ℝ)/β := by
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hβ
  have hH (A : Tangent n) (hA : ‖A‖ < (1/66:ℝ)) :
      ContDiffAt ℝ 2 (referenceSourceHamiltonian n j β α V T t) A :=
    contDiffAt_referenceSourceHamiltonian n j β α V T t A (by norm_num : (0:ℝ) ≤ 1/66) le_rfl
      (fun i => (norm_le_pi_norm A i).trans hA.le)
  have hs (o i : RootIndex n) : 0 ≤ weight n o i := (Real.exp_pos _).le
  have hs1 (o i : RootIndex n) : weight n o i ≤ 1 :=
    weight_le_one n o i
  have hh := Mettapedia.ProbabilityTheory.CompactGibbsLocalization.block_second_moment_le
    calibratedRadius_pos WilsonConditionalFluctuations.calibratedRadius_lt_smoothRadius
    (referenceSourceHamiltonian n j β α V T t) hH b hb hstation (weight n) hs hs1
    (weight_self n)
    (div_pos (mul_pos hβ0 centerGap_pos) (by norm_num)) (weight_mass_le n)
    (fun o A hA v => weighted_hessian n j hα4 hα8 hp hβ hlarge ht0 ht V A v (fun i => (norm_le_pi_norm A i).trans hA) hV T o) S
  norm_num only [Fintype.card_fin] at hh
  convert! hh using 1
  unfold fluctuationEntropy
  field_simp [hβ0.ne',centerGap_pos.ne']
  ring

/-- The source does not change the finite-boundary score budget. -/
theorem source_normalized_score_le (n j : ℕ) {α β p t : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (ht0 : 0 ≤ t) (ht : t ≤ WilsonKineticResponse.sourceRate)
    (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b : Tangent n)
    (hb : ‖b‖ ≤ calibratedRadius/2) (hstation : fderiv ℝ (referenceSourceHamiltonian n j β α V T t) b=0)
    (C : Tangent n) :
    |∫ X in Metric.closedBall 0 calibratedRadius,
      fderiv ℝ (referenceSourceHamiltonian n j β α V T t) X C*Real.exp (-referenceSourceHamiltonian n j β α V T t X)| /
      (∫ X in Metric.closedBall 0 calibratedRadius,Real.exp (-referenceSourceHamiltonian n j β α V T t X)) ≤
        boundaryScoreBudget*(∑ i : RootIndex n,‖C i‖) := by
  have hH (A : Tangent n) (hA : ‖A‖ < (1/66:ℝ)) :
      ContDiffAt ℝ 1 (referenceSourceHamiltonian n j β α V T t) A :=
    (contDiffAt_referenceSourceHamiltonian n j β α V T t A (by norm_num : (0:ℝ) ≤ 1/66) le_rfl
      (fun i => (norm_le_pi_norm A i).trans hA.le)).of_le (by norm_num)
  have hs (o i : RootIndex n) : 0 ≤ weight n o i := (Real.exp_pos _).le
  have hs1 (o i : RootIndex n) : weight n o i ≤ 1 :=
    weight_le_one n o i
  have hh := Mettapedia.ProbabilityTheory.CompactGibbsLocalization.block_normalized_score_le
    calibratedRadius_pos WilsonConditionalFluctuations.calibratedRadius_lt_smoothRadius
    (referenceSourceHamiltonian n j β α V T t) hH b hb (weight n) hs hs1
    (weight_self n) (weight_mass_le n)
    (fun o A hA => source_centered_radial_nonneg n j hα4 hα8 hp hβ hlarge ht0 ht V hV T b A
      (hb.trans (by linarith only [calibratedRadius_pos])) hA hstation o)
    (source_chart_partition_pos n j β α V T t) C
  norm_num only [Fintype.card_fin] at hh
  simpa only [boundaryScoreBudget] using hh



open WilsonKineticLocality

lemma pair_majorant_mul_root_card_le (n j : ℕ) (p : Plaquette 4 (doubleIndex n))
    (y z : Site 4 (doubleIndex n)) (k : ℕ) :
    WilsonKineticResponse.pairJetMajorant j p y z k*((pairRootSupport n p y z).card:ℝ)≤
      WilsonKineticResponse.pairJetMajorant j p y z (k+1) :=
  (mul_le_mul_of_nonneg_left (by exact_mod_cast pairRootSupport_card_le n p y z)
    (WilsonKineticResponse.pairJetMajorant_nonneg j p y z k)).trans
      (pairJetMajorant_mul_card_le j p y z k)

/-- Integrating a local pair response spends exactly two additional
connector moments: the selected fluctuation support and path incidence. -/
theorem mean_pairQuadraticForm_le (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (k : ℕ) (μ : Measure (Tangent n)) (b C : Tangent n) {m : ℝ} (hm : 0≤m)
    (hi : ∀ S : Finset (RootIndex n),Integrable (fun X : Tangent n => ∑ i∈S,‖X i-b i‖^2) μ)
    (hM : ∀ S : Finset (RootIndex n),(∫ X : Tangent n,∑ i∈S,‖X i-b i‖^2 ∂μ)≤m*(S.card:ℝ)) :
    (∫ X : Tangent n,pairQuadraticForm n j T k (X-b) C ∂μ)≤
      m*(6*WilsonKineticResponse.pairResponseBudget (k+2))*(∑ i,‖C i‖) := by
  let F := Plaquette 4 (doubleIndex n) × Site 4 (doubleIndex n) × Site 4 (doubleIndex n)
  let S := fun f : F => pairRootSupport n f.1 f.2.1 f.2.2
  let w := fun f : F => if f.1∈T then WilsonKineticResponse.pairJetMajorant j f.1 f.2.1 f.2.2 k else 0
  have hw (f : F) : 0≤w f := by
    dsimp only [w]
    split_ifs
    · exact WilsonKineticResponse.pairJetMajorant_nonneg j _ _ _ _
    · exact le_rfl
  have hrow (i : RootIndex n) :
      (∑ f : F,if i∈S f then w f*((S f).card:ℝ) else 0)≤6*WilsonKineticResponse.pairResponseBudget (k+2) := by
    have hp (f : F) : (if i∈S f then w f*((S f).card:ℝ) else 0)≤
        (if rootLink n i∈pairEdges f.1 f.2.1 f.2.2 then
          WilsonKineticResponse.pairJetMajorant j f.1 f.2.1 f.2.2 (k+1) else 0) := by
      dsimp only [S,w]
      simp only [mem_pairRootSupport]
      split_ifs <;> first
        | exact le_rfl
        | exact pair_majorant_mul_root_card_le n j _ _ _ k
        | simpa only [zero_mul] using WilsonKineticResponse.pairJetMajorant_nonneg j f.1 f.2.1 f.2.2 (k+1)
    apply (Finset.sum_le_sum (fun f _ => hp f)).trans
    simpa only [F,Fintype.sum_prod_type,Nat.add_assoc] using
      pair_incidence_le (doubleIndex n) j (rootLink n i) (k+1)
  have hh := Mettapedia.ProbabilityTheory.CompactGibbsLocalization.integral_supported_quadratic_le
    μ b C S w hm hw hi hM hrow
  simpa [F,Fintype.sum_prod_type,S,w,ite_mul,Finset.sum_ite_irrel,pairQuadraticForm,Pi.sub_apply] using hh


open WilsonKineticLocality

open SU2WilsonAveragedResolvent SU2WilsonAveragedHaarFrames

def growingWeight (n : ℕ) (o i : RootIndex n) : ℝ := referenceWeight (-spatialRate) n o i
lemma growingWeight_pos (n : ℕ) (o i : RootIndex n) : 0<growingWeight n o i := Real.exp_pos _
lemma growingWeight_self (n : ℕ) (o : RootIndex n) : growingWeight n o o=1 := by
  simp only [growingWeight,referenceWeight,localWeight,dist_self,mul_zero,Real.exp_zero]
lemma growingWeight_trace (n : ℕ) (o : RootIndex n) :
    (∑ i,(growingWeight n o i)⁻¹^2)≤weightMass := by
  have he (i : RootIndex n) : (growingWeight n o i)⁻¹^2=
      Real.exp (-(2*spatialRate)*dist (origin n 0 o) (origin n 0 i)) := by
    rw [growingWeight,referenceWeight,localWeight,←Real.exp_neg,sq,←Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  exact root_weight_sum n o (mul_pos (by norm_num) spatialRate_pos)

def inverseColumnBudget : ℝ := (4/centerGap)*Real.sqrt weightMass
lemma inverseColumnBudget_pos : 0 < inverseColumnBudget :=
  mul_pos (div_pos (by norm_num) centerGap_pos) (Real.sqrt_pos.mpr weightMass_pos)

theorem source_local_inverse (n j : ℕ) {α β p t : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (ht0 : 0 ≤ t) (ht : t ≤ WilsonKineticResponse.sourceRate)
    (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : Tangent n)
    (hB : ∀ i,‖B i‖ ≤ calibratedRadius) (o : RootIndex n) (u : Vector) (hu : ‖u‖ ≤ 1) :
    ∃ v : Tangent n,
      (∀ w : Tangent n,fderiv ℝ (fderiv ℝ (referenceSourceHamiltonian n j β α V T t)) B v w=β*⟪u,w o⟫_ℝ) ∧
      (∑ i : RootIndex n,‖v i‖) ≤ inverseColumnBudget := by
  let D := fderiv ℝ (fderiv ℝ (referenceSourceHamiltonian n j β α V T t)) B
  let f : Tangent n →L[ℝ] ℝ := (β • innerSL ℝ u).comp (ContinuousLinearMap.proj o)
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hβ
  have hpos (v : Tangent n) (hv : v≠0) : 0<D v v :=
    lt_of_lt_of_le (mul_pos (div_pos (mul_pos (mul_pos (by norm_num : (0:ℝ)<3) hβ0) centerGap_pos) (by norm_num)) ((mass_pos_iff v).mpr hv))
      (referenceSourceHamiltonian_hessian_lower n j hα4 hα8 hp hβ0 hlarge ht0 ht V B v hB hV T)
  obtain ⟨v,hv⟩ := exists_bilinear_solve D hpos f
  have hsolve (w : Tangent n) : D v w=β*⟪u,w o⟫_ℝ := hv w
  refine ⟨v,hsolve,?_⟩
  have hgap := referenceSourceHamiltonian_weighted_hessian n j hα4 hα8 hp hβ hlarge ht0 ht
    (η := -spatialRate) (by simpa only [abs_neg] using spatialRate_le_center)
    (by simpa only [abs_neg] using spatialRate_le_decay) V B v hB hV T o
  change (β*centerGap/4)*mass (scale (growingWeight n o) v) ≤
    D v (scale (fun i => (growingWeight n o i)^2) v) at hgap
  rw [hsolve] at hgap
  have hforce : (β*centerGap/4)*mass (scale (growingWeight n o) v) ≤ β*‖v o‖ := by
    apply hgap.trans
    simp only [Mettapedia.ProbabilityTheory.LocalConvexity.scale,growingWeight_self,one_pow,one_smul]
    exact mul_le_mul_of_nonneg_left ((real_inner_le_norm u (v o)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hu)) hβ0.le
  have hh := l1_le_of_weighted_coercivity (growingWeight n o)
    (growingWeight_pos n o) v o (growingWeight_self n o)
    (div_pos (mul_pos hβ0 centerGap_pos) (by norm_num)) hβ0.le weightMass_pos.le
    (growingWeight_trace n o) hforce
  have he : β/(β*centerGap/4)=4/centerGap := by field_simp
  exact hh.trans_eq (by rw [he];unfold inverseColumnBudget;ring)




/-- The cubic path response costs two further connector moments after
normalization. The fixed source rate remains explicit in that cost. -/
def scoreRemainderBudget : ℝ := fluctuationEntropy*
  (2*33*67*WilsonConditionalThird.factorThirdBudget+2048*Real.exp 3+
    162*WilsonKineticResponse.sourceRate*WilsonKineticResponse.pairResponseBudget 5)

lemma scoreRemainderBudget_pos : 0<scoreRemainderBudget := by
  have hD : 0≤WilsonKineticResponse.pairResponseBudget 5 := by
    unfold WilsonKineticResponse.pairResponseBudget
    positivity [WilsonKineticResponse.responseOrder_pos 5]
  unfold scoreRemainderBudget
  positivity [fluctuationEntropy_pos,WilsonConditionalThird.factorThirdBudget_pos,WilsonKineticResponse.sourceRate_pos]

/-- The absolute Taylor remainder is integrated under the actual
reference-sourced law, about that law's own stationary field. -/
theorem source_score_remainder_le (n j : ℕ) {α β p t : ℝ}
    (hα4 : 4≤α) (hα8 : α≤8) (hp : 0≤p) (hβ : 1≤β)
    (hlarge : thermalThreshold 4 p≤β) (ht0 : 0≤t) (ht : t≤WilsonKineticResponse.sourceRate)
    (V : Field n)
    (hV : ∀ q : Plaquette 4 n,‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b C : Tangent n)
    (hb : ‖b‖≤calibratedRadius) (hstat : fderiv ℝ (referenceSourceHamiltonian n j β α V T t) b=0) :
    (∫ X in Metric.closedBall 0 calibratedRadius,
      |fderiv ℝ (referenceSourceHamiltonian n j β α V T t) X C-
        fderiv ℝ (fderiv ℝ (referenceSourceHamiltonian n j β α V T t)) b (X-b) C| *
        Real.exp (-referenceSourceHamiltonian n j β α V T t X)) /
      (∫ X in Metric.closedBall 0 calibratedRadius,Real.exp (-referenceSourceHamiltonian n j β α V T t X))≤
        scoreRemainderBudget*(∑ i,‖C i‖) := by
  let H := referenceSourceHamiltonian n j β α V T t
  let K := Metric.closedBall (0 : Tangent n) calibratedRadius
  let μ := (volume.restrict K).tilted (fun X => -H X)
  let m := fluctuationEntropy/β
  let D (S : Finset (RootIndex n)) (X : Tangent n) := ∑ i∈S,‖X i-b i‖^2
  let L0 (X : Tangent n) := (2*β*WilsonConditionalThird.factorThirdBudget)*
    (∑ f : FactorIndex n 0,D (factorSupport n 0 f) X*(∑ i∈factorSupport n 0 f,‖C i‖))+
      (2048*Real.exp 3)*(∑ i : RootIndex n,‖X i-b i‖^2*‖C i‖)
  let P (X : Tangent n) := pairQuadraticForm n j T 3 (X-b) C
  let L (X : Tangent n) := L0 X+(27*t*β)*P X
  have hβ0 : 0<β := by linarith only [hβ]
  have hm : 0≤m := div_nonneg fluctuationEntropy_pos.le hβ0.le
  have hK : IsCompact K := isCompact_closedBall _ _
  have hiD (S : Finset (RootIndex n)) : Integrable (D S) μ :=
    (Mettapedia.ProbabilityTheory.LogConcave.memLp_tilted_compact volume (fun X => -H X)
      (D S) (by unfold D;fun_prop) hK 1).integrable le_rfl
  have hM (S : Finset (RootIndex n)) : (∫ X,D S X ∂μ)≤m*(S.card:ℝ) := by
    rw [Mettapedia.ProbabilityTheory.LogConcave.integral_tilted_neg]
    exact (source_second_moment_le n j hα4 hα8 hp hβ hlarge ht0 ht V hV T b hb hstat S).trans_eq (by dsimp only [m];ring)
  have hL0 : Continuous L0 := by unfold L0 D;fun_prop
  have hP : Continuous P := by unfold P pairQuadraticForm;fun_prop
  have hL : Continuous L := hL0.add (continuous_const.mul hP)
  have hiL0 : Integrable L0 μ :=
    (Mettapedia.ProbabilityTheory.LogConcave.memLp_tilted_compact volume (fun X => -H X) L0 hL0 hK 1).integrable le_rfl
  have hiP : Integrable P μ :=
    (Mettapedia.ProbabilityTheory.LogConcave.memLp_tilted_compact volume (fun X => -H X) P hP hK 1).integrable le_rfl
  have hmean0 := WilsonConditionalThird.factor_quadratic_mean_le n μ b C hm
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hβ0.le) WilsonConditionalThird.factorThirdBudget_pos.le)
    (by positivity : 0≤2048*Real.exp 3) hiD hM
  have hmeanP := mean_pairQuadraticForm_le n j T 3 μ b C hm hiD hM
  have hD : 0≤WilsonKineticResponse.pairResponseBudget 5 := by
    unfold WilsonKineticResponse.pairResponseBudget
    positivity [WilsonKineticResponse.responseOrder_pos 5]
  have hcoef : m*(33*67*(2*β*WilsonConditionalThird.factorThirdBudget)+2048*Real.exp 3)+
      (27*t*β)*(m*(6*WilsonKineticResponse.pairResponseBudget 5))≤scoreRemainderBudget := by
    have he : m*(33*67*(2*β*WilsonConditionalThird.factorThirdBudget)+2048*Real.exp 3)+
        (27*t*β)*(m*(6*WilsonKineticResponse.pairResponseBudget 5))=
        fluctuationEntropy*(2*33*67*WilsonConditionalThird.factorThirdBudget+
          (2048*Real.exp 3)*(1/β)+162*t*WilsonKineticResponse.pairResponseBudget 5) := by
      dsimp only [m]
      field_simp [hβ0.ne']
      ring
    rw [he]
    unfold scoreRemainderBudget
    apply mul_le_mul_of_nonneg_left _ fluctuationEntropy_pos.le
    have hfrac : 1/β≤(1:ℝ) := (div_le_one hβ0).mpr hβ
    have hh := mul_le_of_le_one_right (by positivity : 0≤2048*Real.exp 3) hfrac
    have htr := mul_le_mul_of_nonneg_right ht (mul_nonneg (by norm_num : (0:ℝ)≤162) hD)
    nlinarith only [hh,htr]
  have hmeanL : (∫ X,L X ∂μ)≤scoreRemainderBudget*(∑ i,‖C i‖) := by
    change (∫ X,L0 X+(27*t*β)*P X ∂μ)≤_
    rw [integral_add hiL0 (hiP.const_mul (27*t*β)),integral_const_mul]
    have hmul := mul_le_mul_of_nonneg_left hmeanP (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤27) ht0) hβ0.le)
    apply (add_le_add hmean0 hmul).trans
    have hsum : 0≤∑ i : RootIndex n,‖C i‖ := Finset.sum_nonneg (fun i _ => norm_nonneg (C i))
    convert (mul_le_mul_of_nonneg_right hcoef hsum) using 1 <;> ring
  apply Mettapedia.ProbabilityTheory.CompactGibbsLocalization.normalized_score_remainder_le
    calibratedRadius_pos WilsonConditionalFluctuations.calibratedRadius_lt_smoothRadius H
    (fun X hX => contDiffAt_referenceSourceHamiltonian_three n j β α V T t X
      (fun i => ((norm_le_pi_norm X i).trans hX.le).trans_lt (by linarith [Real.two_le_pi])))
    b C hb hstat L hL ?_ hmeanL
  intro X hX
  have hh := reference_source_score_remainder_local n j (by linarith only [hα4]) hα8 hβ ht0 ht V T b X C
    (fun i => ((norm_le_pi_norm b i).trans hb).trans (min_le_left _ _))
    (fun i => ((norm_le_pi_norm X i).trans hX).trans (min_le_left _ _))
  rw [hstat] at hh
  simpa only [_root_.zero_apply,sub_zero,H,L,L0,P,D,WilsonDyadicGeometry.scaleIndex,
    SU2WilsonAveragedRootedHistory.NoiseIndex,SU2WilsonAveragedRootedHistory.noiseIndexFintype] using hh


def sourceMeanScoreBudget : ℝ := boundaryScoreBudget+scoreRemainderBudget
lemma sourceMeanScoreBudget_pos : 0 < sourceMeanScoreBudget :=
  add_pos boundaryScoreBudget_pos scoreRemainderBudget_pos

theorem source_linear_response_le (n j : ℕ) {α β p t : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (ht0 : 0 ≤ t) (ht : t ≤ WilsonKineticResponse.sourceRate)
    (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b C : Tangent n)
    (hb : ‖b‖ ≤ calibratedRadius/2) (hstat : fderiv ℝ (referenceSourceHamiltonian n j β α V T t) b=0) :
    |∫ X in Metric.closedBall 0 calibratedRadius,
      fderiv ℝ (fderiv ℝ (referenceSourceHamiltonian n j β α V T t)) b (X-b) C*
        Real.exp (-referenceSourceHamiltonian n j β α V T t X)| /
      (∫ X in Metric.closedBall 0 calibratedRadius,Real.exp (-referenceSourceHamiltonian n j β α V T t X)) ≤
        sourceMeanScoreBudget*(∑ i : RootIndex n,‖C i‖) := by
  have hH (X : Tangent n) (hX : ‖X‖ < (1/66:ℝ)) :
      ContDiffAt ℝ 1 (referenceSourceHamiltonian n j β α V T t) X :=
    (contDiffAt_referenceSourceHamiltonian n j β α V T t X (by norm_num : (0:ℝ) ≤ 1/66) le_rfl
      (fun i => (norm_le_pi_norm X i).trans hX.le)).of_le (by norm_num)
  have hs := source_normalized_score_le n j hα4 hα8 hp hβ hlarge ht0 ht V hV T b hb hstat C
  have hr := source_score_remainder_le n j hα4 hα8 hp hβ hlarge ht0 ht V hV T b C
    (hb.trans (div_le_self calibratedRadius_pos.le (by norm_num : (1:ℝ) ≤ 2))) hstat
  have hh := WilsonConditionalThird.chart_linear_response_le n (referenceSourceHamiltonian n j β α V T t)
    hH b C (source_chart_partition_pos n j β α V T t) hs hr
  exact hh.trans_eq (by unfold sourceMeanScoreBudget;ring)



def sourceMeanBiasBudget : ℝ := sourceMeanScoreBudget*inverseColumnBudget
lemma sourceMeanBiasBudget_pos : 0 < sourceMeanBiasBudget :=
  mul_pos sourceMeanScoreBudget_pos inverseColumnBudget_pos

lemma source_chart_displacement_integrable (n j : ℕ) (β α : ℝ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (b : Tangent n) :
    Integrable (fun X : Tangent n => X-b)
      ((volume.restrict (Metric.closedBall (0 : Tangent n) calibratedRadius)).tilted
        (fun X => -referenceSourceHamiltonian n j β α V T t X)) := by
  let μ := (volume.restrict (Metric.closedBall (0 : Tangent n) calibratedRadius)).tilted
    (fun X => -referenceSourceHamiltonian n j β α V T t X)
  have : IsProbabilityMeasure μ := source_chart_probability n j β α V T t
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
theorem source_mean_norm_le (n j : ℕ) {α β p t : ℝ}
    (hα4 : 4 ≤ α) (hα8 : α ≤ 8) (hp : 0 ≤ p) (hβ : 1 ≤ β)
    (hlarge : thermalThreshold 4 p ≤ β) (ht0 : 0 ≤ t) (ht : t ≤ WilsonKineticResponse.sourceRate)
    (V : Field n)
    (hV : ∀ q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt q i)))-1‖ ≤ p/Real.sqrt β)
    (T : Finset (Plaquette 4 (doubleIndex n))) (b : Tangent n)
    (hb : ‖b‖ ≤ calibratedRadius/2) (hstat : fderiv ℝ (referenceSourceHamiltonian n j β α V T t) b=0) :
    ‖∫ X : Tangent n,X-b
      ∂((volume.restrict (Metric.closedBall 0 calibratedRadius)).tilted
        (fun X => -referenceSourceHamiltonian n j β α V T t X))‖ ≤ sourceMeanBiasBudget/β := by
  let H := referenceSourceHamiltonian n j β α V T t
  let K := Metric.closedBall (0 : Tangent n) calibratedRadius
  let μ := (volume.restrict K).tilted (fun X => -H X)
  let m : Tangent n := ∫ X,X-b ∂μ
  have hi : Integrable (fun X : Tangent n => X-b) μ := source_chart_displacement_integrable n j β α V T t b
  have hZ := source_chart_partition_pos n j β α V T t
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hβ
  have hbn (i : RootIndex n) : ‖b i‖ ≤ calibratedRadius :=
    ((norm_le_pi_norm b i).trans hb).trans (div_le_self calibratedRadius_pos.le (by norm_num : (1:ℝ) ≤ 2))
  have hroot (o : RootIndex n) (u : Vector) (hu : ‖u‖ ≤ 1) :
      |⟪u,m o⟫_ℝ| ≤ sourceMeanBiasBudget/β := by
    obtain ⟨v,hv,hvbound⟩ := source_local_inverse n j hα4 hα8 hp hβ hlarge ht0 ht V hV T b hbn o u hu
    have hc := (contDiffAt_referenceSourceHamiltonian n j β α V T t b calibratedRadius_pos.le
      (min_le_left _ _) hbn).isSymmSndFDerivAt (by norm_num)
    have hpoint (X : Tangent n) : fderiv ℝ (fderiv ℝ H) b (X-b) v =
        β*⟪u,X o-b o⟫_ℝ := by rw [hc.eq,hv];rfl
    have hh := (source_linear_response_le n j hα4 hα8 hp hβ hlarge ht0 ht V hV T b v hb hstat).trans
      (mul_le_mul_of_nonneg_left hvbound sourceMeanScoreBudget_pos.le)
    change |∫ X in K,fderiv ℝ (fderiv ℝ H) b (X-b) v*Real.exp (-H X)| /
      (∫ X in K,Real.exp (-H X)) ≤ sourceMeanScoreBudget*(inverseColumnBudget) at hh
    simp only [hpoint,mul_assoc,integral_const_mul,abs_mul,abs_of_pos hβ0,mul_div_assoc] at hh
    have hs : |∫ X in K,⟪u,X o-b o⟫_ℝ*Real.exp (-H X)| /
        (∫ X in K,Real.exp (-H X)) ≤ sourceMeanBiasBudget/β := by
      apply (le_div_iff₀ hβ0).mpr
      change _ ≤ sourceMeanScoreBudget*(inverseColumnBudget)
      nlinarith only [hh]
    let L : Tangent n →L[ℝ] ℝ := (innerSL ℝ u).comp (ContinuousLinearMap.proj o)
    have he : (∫ X,⟪u,X o-b o⟫_ℝ ∂μ)=⟪u,m o⟫_ℝ := L.integral_comp_comm hi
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



/-- The source-value Taylor remainder charges one additional connector
moment per selected anchor, with no sum over the ambient volume. -/
theorem mean_pairSquareForm_le (n j : ℕ) (T : Finset (Plaquette 4 (doubleIndex n)))
    (k : ℕ) (μ : Measure (Tangent n)) (b : Tangent n) {m : ℝ} (hm : 0≤m)
    (hi : ∀ S : Finset (RootIndex n),Integrable (fun X : Tangent n => ∑ i∈S,‖X i-b i‖^2) μ)
    (hM : ∀ S : Finset (RootIndex n),(∫ X : Tangent n,∑ i∈S,‖X i-b i‖^2 ∂μ)≤m*(S.card:ℝ)) :
    (∫ X : Tangent n,pairSquareForm n j T k (X-b) ∂μ)≤
      m*WilsonKineticResponse.pairResponseBudget (k+1)*(T.card:ℝ) := by
  let F := Plaquette 4 (doubleIndex n) × Site 4 (doubleIndex n) × Site 4 (doubleIndex n)
  let S := fun f : F => pairRootSupport n f.1 f.2.1 f.2.2
  let w := fun f : F => if f.1∈T then WilsonKineticResponse.pairJetMajorant j f.1 f.2.1 f.2.2 k else 0
  have hw (f : F) : 0≤w f := by
    dsimp only [w]
    split_ifs
    · exact WilsonKineticResponse.pairJetMajorant_nonneg j _ _ _ _
    · exact le_rfl
  have hcoef : (∑ f : F,w f*((S f).card:ℝ))≤WilsonKineticResponse.pairResponseBudget (k+1)*(T.card:ℝ) := by
    have h : (∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
        WilsonKineticResponse.pairJetMajorant j p y z k*((pairRootSupport n p y z).card:ℝ))≤
        WilsonKineticResponse.pairResponseBudget (k+1)*(T.card:ℝ) := by
      calc
        _ ≤ ∑ p∈T,∑ y : Site 4 (doubleIndex n),∑ z : Site 4 (doubleIndex n),
          WilsonKineticResponse.pairJetMajorant j p y z (k+1) :=
          Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun y _ =>
            Finset.sum_le_sum (fun z _ => pair_majorant_mul_root_card_le n j p y z k)))
        _ ≤ ∑ _p∈T,WilsonKineticResponse.pairResponseBudget (k+1) :=
          Finset.sum_le_sum (fun p _ => pair_majorant_sum_le j p (k+1))
        _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul];ring
    simpa [F,Fintype.sum_prod_type,S,w,ite_mul,Finset.sum_ite_irrel] using h
  have hh := Mettapedia.ProbabilityTheory.CompactGibbsLocalization.integral_supported_square_le μ b S w hw hi hM
  have hs := hh.trans (mul_le_mul_of_nonneg_left hcoef hm)
  simpa [F,Fintype.sum_prod_type,S,w,ite_mul,Finset.sum_ite_irrel,pairSquareForm,Pi.sub_apply,mul_assoc] using hs

end Mettapedia.QuantumTheory.YangMills.WilsonConditionalReferenceSource
