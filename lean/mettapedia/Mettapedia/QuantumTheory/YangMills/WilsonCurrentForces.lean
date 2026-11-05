/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentSources

/-!
# The force of the actual regular generated Wilson prior

The first derivative is evaluated with its actual normalized posterior.
For first-chart radius and exterior at most r<=1 and output displacement
at most d, its directional score is bounded by

  alpha*beta*(6*r+d)*sum_l norm(A_l).

At the next reference lift the exact normalized kernel and Haar terms
have zero force. The root insertion preserves the counting l1 norm, so
the generated conditional force is bounded by 48*beta*r per root.
The physical source adds its retained-curvature force explicitly.

These estimates do not locate a minimum by themselves. A spatially
weighted inverse is still required to turn a local force estimate into
a volume-independent bound on each coordinate of the minimum. The radius
factor is not an inductive per-level enlargement.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Finset MeasureTheory Set Filter
open scoped Classical Quaternion InnerProductSpace Topology ContDiff
namespace Mettapedia.QuantumTheory.YangMills.WilsonCurrentForces
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge SU2WilsonCoordinates
open SU2WilsonAveragedBlock SU2WilsonAveragedRooted SU2WilsonAveragedSmallFieldHessian
open WilsonRegularCovariance WilsonRegularOutput WilsonRegularCurrent WilsonCurrentSources
open WilsonFixedChartSchur WilsonRegularSchur WilsonLogChartContact WilsonCurrentChart
open WilsonCycleResponse WilsonFlatGaussianSources WilsonFlatKineticElimination
open SU2WilsonAveragedHaarQuadratic SU2WilsonAveragedNormalizer WilsonConditionalThird
open Mettapedia.ProbabilityTheory.LogConcave
open WilsonConditionalSources (selectedEnergy contDiff_selectedEnergy)

lemma tangentMark_bound (R : Chart) {r d : ℝ} (hr : 0≤r) (hr1 : r≤1) (_hd : 0≤d)
    (W : Field R.n) (hW : ∀l,‖quaternion (W l)-quaternion (R.retained l)‖≤d)
    (A : Link 4 R.n→Vector) (X : Noise R) (hX : ‖X‖≤r)
    (hb : ∀i∉R.region,‖R.exterior i‖≤r) :
    |tangentMark R W A X|≤(R.α*R.β)*(6*r+d)*(∑l,‖A l‖) := by
  have hx:=norm_freezeCoordinates_le R.region R.exterior X hr hX hb
  have hs : 0≤R.α*R.β:=mul_nonneg (by linarith [R.width_lower]) (by linarith [R.coupling])
  have hh (l : Link 4 R.n) :
      |meanPair R.n R.retained l (imaginary (A l)*quaternion (W l))
        (freezeCoordinates R.region R.exterior X)|≤‖A l‖*(6*r+d) :=
    (mean_pair_tangent_bound R.n R.retained W l (A l) _ (hx.trans hr1)).trans
      (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hx (by norm_num)) (hW l)) (norm_nonneg _))
  unfold tangentMark
  rw [abs_mul,abs_neg,abs_of_nonneg hs]
  exact (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun l _=>hh l))) hs).trans_eq (by rw [←sum_mul];ring)

/-- No source bound is transported: the force is re-derived from the
exact current posterior with the first region and exterior unchanged. -/
theorem output_force_bound (R : Chart) {r d : ℝ} (hr : 0≤r) (hr1 : r≤1) (hd : 0≤d)
    (hR : R.r≤r) (W : Field R.n)
    (hW : ∀l,‖quaternion (W l)-quaternion (R.retained l)‖≤d)
    (hb : ∀i∉R.region,‖R.exterior i‖≤r) (A : Link 4 R.n→Vector) :
    |score (fun U=>-Real.log (outputRatio R U)) W A|≤
      (R.α*R.β)*(6*r+d)*(∑l,‖A l‖) := by
  rw [output_score_integral]
  let μ:=posteriorLaw R W
  let := posteriorLaw_probability R W
  have hc : Continuous (tangentMark R W A) := by
    unfold tangentMark
    exact (continuous_finsetSum _ (fun l _=>
      (meanPair_smooth R.n R.retained l _).continuous.comp
        (contDiff_freezeCoordinates R.region R.exterior (k:=2)).continuous)).const_mul _
  have hi : Integrable (tangentMark R W A) μ :=
    (memLp_tilted_ball R.r (fun X=>-posteriorHamiltonian R W X) _ hc 1).integrable (by simp)
  have hae : ∀ᵐX∂μ,‖X‖≤r := by
    apply (tilted_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with X hX
    exact (show ‖X‖<R.r by simpa using hX).le.trans hR
  have hh:=integral_mono_ae hi.norm (integrable_const
    ((R.α*R.β)*(6*r+d)*(∑l,‖A l‖))) (hae.mono (fun X hX=>by
      simpa only [Real.norm_eq_abs] using tangentMark_bound R hr hr1 hd W hW A X hX hb))
  rw [integral_const,probReal_univ,smul_eq_mul,one_mul] at hh
  exact (norm_integral_le_integral_norm _).trans hh

lemma rootVectorL_l1 (n : ℕ) (A : Tangent n) :
    (∑l,‖rootVectorL n A l‖)=∑i,‖A i‖ := by
  have he (l : Link 4 (doubleIndex n)) :
      ‖rootVectorL n A l‖=rootedAmplitude n (fun i=>‖A i‖) l := by
    obtain ⟨e,rfl⟩:=(blockIndexEquiv 4 n).surjective l
    rcases e with (k|k)|k
    all_goals change ‖vectorL (rootJet n A _)‖=_
    all_goals simp only [rootJet,WilsonConditionalCoercivity.rootedExtension,
      rootedAmplitude,Equiv.symm_apply_apply]
    · simp
    · simp [vectorL_imaginary]
    · split_ifs <;> simp [vectorL_imaginary]
  simp_rw [he]
  exact WilsonConditionalCenter.rootedAmplitude_sum n _

private lemma cast_l1 {n m : ℕ} (h : n=m) (A : Link 4 n→Vector) :
    (∑l,‖(h ▸ A) l‖)=∑l,‖A l‖ := by subst m;rfl

lemma rootChartL_l1 (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n) (A : Tangent n) :
    (∑l,‖rootChartL R hn A l‖)=∑i,‖A i‖ := by
  rw [rootChartL_apply,cast_l1,rootVectorL_l1]

lemma prior_force_identity (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    (V : Field n) (hbase : hn ▸ R.retained=referenceLift V) (A : Tangent n) :
    fderiv ℝ (fun X=>-Real.log (prior R hn (rootedChart n V X))) 0 A=
      score (fun U=>-Real.log (outputRatio R U)) R.retained (rootChartL R hn A) := by
  have he : (fun X=>-Real.log (prior R hn (rootedChart n V X)))=
      (pullback (fun U=>-Real.log (outputRatio R U)) R.retained) ∘ rootChartL R hn := by
    funext X
    rw [prior_chart R hn V hbase]
    rfl
  rw [he,fderiv_comp _ ((logOutput_smooth R R.retained).differentiable (by norm_num) _)
    (rootChartL R hn).differentiableAt,ContinuousLinearMap.fderiv]
  simp only [ContinuousLinearMap.comp_apply,map_zero,WilsonCycleResponse.score]

lemma prior_force_bound (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    {r : ℝ} (hr : 0≤r) (hr1 : r≤1) (hR : R.r≤r)
    (hb : ∀i∉R.region,‖R.exterior i‖≤r) (A : Tangent n) :
    |fderiv ℝ (fun X=>-Real.log (prior R hn (rootedChart n V X))) 0 A|≤
      48*R.β*r*(∑i,‖A i‖) := by
  rw [prior_force_identity R hn V hbase]
  have h:=output_force_bound R hr hr1 (by norm_num : (0:ℝ)≤0) hR R.retained
    (fun l=>by simp) hb (rootChartL R hn A)
  rw [rootChartL_l1,add_zero] at h
  have hh:=mul_le_mul_of_nonneg_right R.width_upper
    (show 0≤6*R.β*r*(∑i,‖A i‖) by positivity [R.coupling])
  exact h.trans (by nlinarith only [hh])

lemma kernelHaar_eq_correction (n : ℕ) (s : ℝ) (V : Field n) :
    kernelHaar n s V=WilsonConditionalCenter.chartCorrection n 1 s V := by
  funext X
  rw [WilsonConditionalCenter.chartCorrection_eq]
  simp only [kernelHaar,relativeKernelCost_eq,sum_add_distrib,←mul_sum,one_mul,mul_one]
  rfl

lemma kernelHaar_force_zero (n : ℕ) {s : ℝ} (hs : 0≤s) (V : Field n) :
    fderiv ℝ (kernelHaar n s V) 0=0 := by
  rw [kernelHaar_eq_correction]
  exact (WilsonConditionalCenter.chartCorrection_localMin n (by norm_num : (0:ℝ)≤1) hs V).fderiv_eq_zero

lemma current_force_identity (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    {s : ℝ} (hs : 0≤s) (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (A : Tangent n) :
    fderiv ℝ (hamiltonian R hn s V) 0 A=
      score (fun U=>-Real.log (outputRatio R U)) R.retained (rootChartL R hn A) := by
  let P (X : Tangent n):= -Real.log (prior R hn (rootedChart n V X))
  have hp : DifferentiableAt ℝ P 0 := (prior_chart_smooth R hn V hbase).differentiable (by norm_num) 0
  have hh : DifferentiableAt ℝ (hamiltonian R hn s V) 0 :=
    (hamiltonian_smooth_at R hn s V hbase 0 (by simp)).differentiableAt (by norm_num)
  have hk : DifferentiableAt ℝ (kernelHaar n s V) 0 := by
    have he : kernelHaar n s V=(fun X=>hamiltonian R hn s V X-P X) := by
      funext X
      unfold hamiltonian kernelHaar P
      ring
    rw [he]
    exact hh.sub hp
  have he : hamiltonian R hn s V=P+kernelHaar n s V := rfl
  rw [he,fderiv_add hp hk,kernelHaar_force_zero n hs V,add_zero]
  exact prior_force_identity R hn V hbase A

lemma current_force_bound (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    {s : ℝ} (hs : 0≤s) (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    {r : ℝ} (hr : 0≤r) (hr1 : r≤1) (hR : R.r≤r)
    (hb : ∀i∉R.region,‖R.exterior i‖≤r) (A : Tangent n) :
    |fderiv ℝ (hamiltonian R hn s V) 0 A|≤48*R.β*r*(∑i,‖A i‖) := by
  rw [current_force_identity R hn hs V hbase,←prior_force_identity R hn V hbase]
  exact prior_force_bound R hn V hbase hr hr1 hR hb A

lemma source_fderiv (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    (s : ℝ) (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (T : Finset (Plaquette 4 (doubleIndex n))) (t : ℝ) (B A : Tangent n) (hB : ‖B‖<1) :
    fderiv ℝ (sourceHamiltonian R hn s V T t) B A=
      fderiv ℝ (hamiltonian R hn s V) B A-t*R.β*fderiv ℝ (selectedEnergy n V T) B A := by
  have hH:=(hamiltonian_smooth_at R hn s V hbase B hB).differentiableAt (by norm_num)
  have hF:=(contDiff_selectedEnergy n V T).differentiable (by simp) B
  exact congrArg (fun L : (Tangent n)→L[ℝ] ℝ=>L A)
    ((hH.hasFDerivAt.sub (hF.hasFDerivAt.const_mul (t*R.β))).fderiv)


lemma source_force_bound (R : Chart) {n : ℕ} (hn : R.n=doubleIndex n)
    {s t θ : ℝ} (hs : 0≤s) (ht : 0≤t) (hθ : 0≤θ)
    (V : Field n) (hbase : hn ▸ R.retained=referenceLift V)
    (hreg : WilsonCovariantCommutator.Regular V θ)
    {r : ℝ} (hr : 0≤r) (hr1 : r≤1) (hR : R.r≤r)
    (hb : ∀i∉R.region,‖R.exterior i‖≤r)
    (T : Finset (Plaquette 4 (doubleIndex n))) (A : Tangent n) :
    |fderiv ℝ (sourceHamiltonian R hn s V T t) 0 A|≤
      R.β*(48*r+18*t*θ)*(∑i,‖A i‖) := by
  rw [source_fderiv R hn s V hbase T t 0 A (by simp)]
  have hβ0 : 0≤R.β:=by linarith [R.coupling]
  have h1:=current_force_bound R hn hs V hbase hr hr1 hR hb A
  have h2:=WilsonConditionalSources.selectedEnergy_force_bound n V hθ
    (WilsonCurvedReserve.regular_plaquette_bound V θ hreg) T A
  have h3:=mul_le_mul_of_nonneg_left h2 (mul_nonneg ht hβ0)
  have hh:=abs_sub (fderiv ℝ (hamiltonian R hn s V) 0 A)
    (t*R.β*fderiv ℝ (selectedEnergy n V T) 0 A)
  rw [abs_mul,abs_of_nonneg (mul_nonneg ht hβ0)] at hh
  nlinarith only [h1,h3,hh]

end Mettapedia.QuantumTheory.YangMills.WilsonCurrentForces
