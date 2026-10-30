/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.CurvatureBrascampLieb
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalSourceVariance
import Mettapedia.QuantumTheory.YangMills.WilsonCoherentConcentration
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalReference
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Fresh curvature sources for Wilson integration charts

The physical Wilson source and the existing positive-reference source are
exactly one half of a squared finite curvature vector. Their first responses
therefore factor through its genuine differential, with squared dual-vector
bound `2 F`. Their Hessians retain the curvature acceleration contact.
The positive-reference vector uses the existing nonlinear source rows,
including their ordered connectors and scalar quaternion components.
Its rank is twelve per plaquette; the rank-nine identity-tangent reduction
is not used at a general retained background.

On the original normalized product-ball chart, a matched kinetic lower bound
`Hsecond >= beta*q*norm(D curvature)^2` under every required positive tilt
implies a fresh source moment bound. For the positive-reference source it is

`E exp(sigma*beta*F_T) <=
 exp(sigma*exp(2*sigma/q)*(6*card(T)/q + beta*norm(E curvature)^2/2))`.

A bound `beta*norm(E curvature)^2 <= C0*card(T)` gives entropy
`sigma*exp(2*sigma/q)*(6/q + C0/2)` per selected plaquette. These constants
precede volume, reference index, retained background and the selected set.
The actual current potential is used afresh; no earlier source estimate is
transported. Compact reference-volume and source normalizations are exact.

The potential remains an explicit input. It must contain the actual kernel,
Haar and generated interactions when used for Wilson integration. The kinetic
hypothesis is required under every tilt on the enlarged chart, and a nonzero
curvature mean is retained. Proving these hypotheses for current generated
laws and reconstructing their full Haar bad-region sectors remain separate
from this regular-chart comparison.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
noncomputable section
open MeasureTheory Set Filter Finset
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonCurvatureSource
open StrongCouplingCrossing WilsonDyadicGeometry WilsonBlockGauge
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedRooted SU2WilsonAveragedBlock
open SU2WilsonAveragedSmallFieldVariance SU2WilsonBlockIntegration
open SU2WilsonAveragedSmallFieldHessian SU2WilsonAveragedHessian
open WilsonConditionalSources WilsonConditionalSourceVariance WilsonConditionalCenter
open Mettapedia.ProbabilityTheory.CurvatureBrascampLieb

abbrev CurvatureSpace (n : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) :=
  PiLp 2 (fun _ : T=>ℍ)

/-- The actual ordered SU(2) holonomy chord, with all selected plaquettes retained. -/
def selectedCurvature (n : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (B : Tangent n) : CurvatureSpace n T:=WithLp.toLp 2 (fun p=>
      quaternion (holonomy (fun i=>rootedChart n V B (linkAt p.val i)))-1)

lemma contDiff_selectedCurvature (n : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) :
    ContDiff ℝ ω (selectedCurvature n V T):=by
  apply contDiff_piLp' 2
  intro p
  have h (i : Fin 4):=contDiff_quaternion_rootedChart n V (linkAt p.val i)
  have hs (i : Fin 4) : ContDiff ℝ ω (fun A : Tangent n=>
      star (quaternion (rootedChart n V A (linkAt p.val i)))):=
    (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (h i)
  simpa only [selectedCurvature,holonomy,quaternion_mul,
    SU2WilsonAveragedLinearization.quaternion_inv_star] using
    ((((h 0).mul (h 1)).mul (hs 2)).mul (hs 3)).sub contDiff_const

lemma selectedCurvature_norm_sq (n : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : Tangent n) :
    ‖selectedCurvature n V T B‖^2=2*selectedEnergy n V T B:=by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [selectedCurvature,norm_quaternion_sub_one_sq]
  rw [←Finset.mul_sum]
  congr 1
  change (∑p : T,potential (holonomy (fun i=>rootedChart n V B (linkAt p.val i))))=
    ∑p∈T,potential (holonomy (fun i=>rootedChart n V B (linkAt p i)))
  exact Finset.sum_coe_sort T (fun p : Plaquette 4 (doubleIndex n)=>
    potential (holonomy (fun i=>rootedChart n V B (linkAt p i))))

lemma selectedEnergy_eq_half_norm_sq (n : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) :
    selectedEnergy n V T=fun B=>(1/2:ℝ)*‖selectedCurvature n V T B‖^2:=by
  funext B
  rw [selectedCurvature_norm_sq]
  ring

/-- The gradient factorization is exact, even at zero plaquette chord. -/
lemma selectedEnergy_fderiv_curvature (n : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n) :
    fderiv ℝ (selectedEnergy n V T) B A=
      ⟪selectedCurvature n V T B,fderiv ℝ (selectedCurvature n V T) B A⟫_ℝ:=by
  rw [selectedEnergy_eq_half_norm_sq]
  exact fderiv_half_norm_sq _ ((contDiff_selectedCurvature n V T).of_le (by simp)) B A

/-- Every nonlinear holonomy contact remains in the true Hessian. -/
lemma selectedEnergy_hessian_curvature (n : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n) :
    fderiv ℝ (fderiv ℝ (selectedEnergy n V T)) B A A=
      ‖fderiv ℝ (selectedCurvature n V T) B A‖^2+
        ⟪selectedCurvature n V T B,fderiv ℝ (fderiv ℝ (selectedCurvature n V T)) B A A⟫_ℝ:=by
  rw [selectedEnergy_eq_half_norm_sq]
  exact hessian_half_norm_sq _ ((contDiff_selectedCurvature n V T).of_le (by simp)) B A

/-- A matched curvature Hessian suffices for the actual Wilson score, with coefficient two. -/
theorem selectedEnergy_variance_of_kinetic (n : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) {r R k : ℝ} (hr : 0<r) (hrR : 2*r<R)
    (hk : 0<k) (H : Tangent n→ℝ)
    (hH : ∀B,‖B‖<R→ContDiffAt ℝ 2 H B)
    (hkin : ∀B,‖B‖≤2*r→∀A,
      k*‖fderiv ℝ (selectedCurvature n V T) B A‖^2≤fderiv ℝ (fderiv ℝ H) B A A) :
    _root_.ProbabilityTheory.variance (selectedEnergy n V T)
      ((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-H B))≤
      (2/k)*∫B,selectedEnergy n V T B
        ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-H B)) :=by
  exact euclideanBlock_variance_curvature hr hrR H (selectedEnergy n V T) hH
    ((contDiff_selectedEnergy n V T).of_le (by simp))
    (fderiv ℝ (selectedCurvature n V T)) (selectedCurvature n V T) hk (by norm_num)
    (fun B _=>selectedEnergy_nonneg n V T B)
    (fun B _ A=>selectedEnergy_fderiv_curvature n V T B A)
    (fun B _=>(selectedCurvature_norm_sq n V T B).le) hkin


lemma curvatureSpace_finrank (n : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    Module.finrank ℝ (CurvatureSpace n T)=4*T.card:=by
  rw [(PiLp.continuousLinearEquiv 2 ℝ (fun _ : T=>ℍ)).toLinearEquiv.finrank_eq,
    Module.finrank_pi_fintype]
  simp [Quaternion.finrank_eq_four,Nat.mul_comm]

/-- Selected rank, rather than ambient volume, pays the fluctuation term.
The actual nonzero source mean is included. -/
theorem selectedEnergy_mean_of_kinetic (n : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) {r R k : ℝ} (hr : 0<r) (hrR : 2*r<R)
    (hk : 0<k) (H : Tangent n→ℝ)
    (hH : ∀B,‖B‖<R→ContDiffAt ℝ 2 H B)
    (hkin : ∀B,‖B‖≤2*r→∀A,
      k*‖fderiv ℝ (selectedCurvature n V T) B A‖^2≤fderiv ℝ (fderiv ℝ H) B A A) :
    k*(∫B,selectedEnergy n V T B
      ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-H B)))≤
      2*(T.card:ℝ)+(k/2)*‖∫B,selectedCurvature n V T B
        ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-H B))‖^2 :=by
  have hh:=euclideanBlock_curvature_secondMoment_basis
    (stdOrthonormalBasis ℝ (CurvatureSpace n T)) hr hrR hk H (selectedCurvature n V T) hH
    ((contDiff_selectedCurvature n V T).of_le (by simp)) hkin
  simp only [selectedCurvature_norm_sq,integral_const_mul,Fintype.card_fin,curvatureSpace_finrank,
    Nat.cast_mul,Nat.cast_ofNat] at hh
  linarith only [hh]


section ChartLaw
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Positive actual chart density; no reference normalization is substituted. -/
def chartWeight {r : ℝ} (H : E→ℝ) (hH : ContinuousOn H (Metric.closedBall 0 r)) :
    C(Metric.closedBall (0 : E) r,ℝ):=
  ⟨fun x=>Real.exp (-H x),hH.neg.rexp.domRestrict⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] in
lemma chartWeight_pos {r : ℝ} (H : E→ℝ) (hH : ContinuousOn H (Metric.closedBall 0 r))
    (x : Metric.closedBall (0 : E) r) : 0<chartWeight H hH x:=Real.exp_pos _

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] in
/-- Source tilting retains the original compact probability measure and exact weight. -/
lemma chart_tilt_law {r : ℝ} (H F : E→ℝ) (hH : ContinuousOn H (Metric.closedBall 0 r))
    (hF : Continuous F) (t : ℝ) :
    WilsonBlockElimination.normalizedLaw (Mettapedia.ProbabilityTheory.LogConcave.closedBallProbability r)
      (WilsonCoherentConcentration.tiltWeight (chartWeight H hH)
        ⟨fun x=>F x,hF.comp continuous_subtype_val⟩ t)=
      (Mettapedia.ProbabilityTheory.LogConcave.closedBallProbability r).tilted
        (fun x=>-(H x-t*F x)):=by
  rw [WilsonBlockElimination.normalizedLaw_eq_tilted_log _ _
    (WilsonCoherentConcentration.tiltWeight_pos _ _ (chartWeight_pos H hH) t)]
  congr 1
  funext x
  simp only [WilsonCoherentConcentration.tiltWeight,chartWeight,ContinuousMap.coe_mk,
    Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _),Real.log_exp]
  ring

lemma chart_tilt_mean {r : ℝ} (hr : 0<r) (H F : E→ℝ)
    (hH : ContinuousOn H (Metric.closedBall 0 r)) (hF : Continuous F) (t : ℝ) :
    WilsonBlockElimination.expectation (Mettapedia.ProbabilityTheory.LogConcave.closedBallProbability r)
      (WilsonCoherentConcentration.tiltWeight (chartWeight H hH)
        ⟨fun x=>F x,hF.comp continuous_subtype_val⟩ t)
      ⟨fun x=>F x,hF.comp continuous_subtype_val⟩=
      ∫x,F x ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun x=>-(H x-t*F x))):=by
  have : IsProbabilityMeasure (Mettapedia.ProbabilityTheory.LogConcave.closedBallProbability (E:=E) r):=
    Mettapedia.ProbabilityTheory.LogConcave.closedBallProbability_probability hr
  rw [←WilsonBlockElimination.integral_normalizedLaw _ _
    (WilsonCoherentConcentration.tiltWeight_pos _ _ (chartWeight_pos H hH) t),chart_tilt_law H F hH hF t]
  exact Mettapedia.ProbabilityTheory.LogConcave.integral_closedBallProbability_tilted hr
    (fun x=>H x-t*F x) F

lemma chart_tilt_variance {r : ℝ} (hr : 0<r) (H F : E→ℝ)
    (hH : ContinuousOn H (Metric.closedBall 0 r)) (hF : Continuous F) (t : ℝ) :
    WilsonBlockElimination.covariance (Mettapedia.ProbabilityTheory.LogConcave.closedBallProbability r)
      (WilsonCoherentConcentration.tiltWeight (chartWeight H hH)
        ⟨fun x=>F x,hF.comp continuous_subtype_val⟩ t)
      ⟨fun x=>F x,hF.comp continuous_subtype_val⟩ ⟨fun x=>F x,hF.comp continuous_subtype_val⟩=
      _root_.ProbabilityTheory.variance F
        ((volume.restrict (Metric.closedBall 0 r)).tilted (fun x=>-(H x-t*F x))):=by
  have : IsProbabilityMeasure (Mettapedia.ProbabilityTheory.LogConcave.closedBallProbability (E:=E) r):=
    Mettapedia.ProbabilityTheory.LogConcave.closedBallProbability_probability hr
  rw [←WilsonBlockElimination.covariance_normalizedLaw _ _
    (WilsonCoherentConcentration.tiltWeight_pos _ _ (chartWeight_pos H hH) t),chart_tilt_law H F hH hF t]
  change _root_.ProbabilityTheory.covariance (fun x : Metric.closedBall (0:E) r=>F x)
    (fun x=>F x) ((Mettapedia.ProbabilityTheory.LogConcave.closedBallProbability r).tilted
      (fun x=>-(H x-t*F x)))=_
  rw [_root_.ProbabilityTheory.covariance_self (X:=fun x : Metric.closedBall (0:E) r=>F x)
    (by fun_prop),
    _root_.ProbabilityTheory.variance_eq_integral (X:=fun x : Metric.closedBall (0:E) r=>F x) (by fun_prop),
    _root_.ProbabilityTheory.variance_eq_integral hF.measurable.aemeasurable]
  rw [Mettapedia.ProbabilityTheory.LogConcave.integral_closedBallProbability_tilted hr
    (fun x=>H x-t*F x) F]
  exact Mettapedia.ProbabilityTheory.LogConcave.integral_closedBallProbability_tilted hr
    (fun x=>H x-t*F x) (fun x=>(F x-(∫x,F x
      ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun x=>-(H x-t*F x)))))^2)


/-- Exact compact normalization connects the existing tilt calculus to the actual chart law. -/
theorem chart_exp_moment_of_variance {r : ℝ} (hr : 0<r)
    (H F : E→ℝ) (hH : ContinuousOn H (Metric.closedBall 0 r)) (hF : Continuous F)
    (hF0 : ∀x,0≤F x) {v T : ℝ} (hv : 0≤v) (hT : 0≤T)
    (hvar : ∀t∈Icc 0 T,
      _root_.ProbabilityTheory.variance F ((volume.restrict (Metric.closedBall 0 r)).tilted
        (fun x=>-(H x-t*F x)))≤
      v*(∫x,F x ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun x=>-(H x-t*F x))))) :
    (∫x,Real.exp (T*F x) ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun x=>-H x)))≤
      Real.exp (T*Real.exp (v*T)*(∫x,F x ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun x=>-H x)))):=by
  let X:=Metric.closedBall (0 : E) r
  let W : C(X,ℝ):=chartWeight H hH
  let f : C(X,ℝ):=⟨fun x=>F x,hF.comp continuous_subtype_val⟩
  let μ:=Mettapedia.ProbabilityTheory.LogConcave.closedBallProbability (E:=E) r
  have : IsProbabilityMeasure μ:=Mettapedia.ProbabilityTheory.LogConcave.closedBallProbability_probability hr
  have : Nonempty X:=⟨⟨0,by simpa only [X,Metric.mem_closedBall,dist_self] using hr.le⟩⟩
  have hW : ∀x,0<W x:=chartWeight_pos H hH
  have hv' (t : ℝ) (ht : t∈Icc 0 T) :
      WilsonBlockElimination.covariance μ (WilsonCoherentConcentration.tiltWeight W f t) f f≤
        v*WilsonBlockElimination.expectation μ (WilsonCoherentConcentration.tiltWeight W f t) f:=by
    rw [chart_tilt_variance hr H F hH hF t,chart_tilt_mean hr H F hH hF t]
    exact hvar t ht
  have hlog:=WilsonCoherentConcentration.tiltLogMoment_le_of_variance μ W f hW
    (fun x=>hF0 x) hv hT hv'
  have hmean : WilsonBlockElimination.expectation μ W f=
      ∫x,F x ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun x=>-H x)):=by
    have hh:=chart_tilt_mean hr H F hH hF 0
    simpa only [WilsonCoherentConcentration.tiltWeight_zero,zero_mul,sub_zero] using hh
  rw [hmean] at hlog
  have hmgf:=Real.exp_le_exp.mpr hlog
  rw [WilsonCoherentConcentration.exp_tiltLogMoment μ W f hW] at hmgf
  have hlaw:=chart_tilt_law H F hH hF 0
  simp only [WilsonCoherentConcentration.tiltWeight_zero,zero_mul,sub_zero] at hlaw
  rw [hlaw] at hmgf
  change (∫x : X,Real.exp (T*F x)
    ∂(Mettapedia.ProbabilityTheory.LogConcave.closedBallProbability r).tilted (fun x=>-H x))≤_ at hmgf
  rw [Mettapedia.ProbabilityTheory.LogConcave.integral_closedBallProbability_tilted hr H
    (fun x=>Real.exp (T*F x))] at hmgf
  exact hmgf

end ChartLaw


/-- Fresh compact source comparison for a finite curvature vector.
Its actual mean is retained and the selected rank is explicit. -/
theorem chart_curvature_source_exp {ι κ Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (b : OrthonormalBasis κ ℝ Y)
    {β q σ r R : ℝ} (hβ : 0<β) (hq : 0<q) (hσ : 0≤σ) (hr : 0<r) (hrR : 2*r<R)
    (H F : (ι→EuclideanSpace ℝ (Fin 3))→ℝ)
    (C : (ι→EuclideanSpace ℝ (Fin 3))→Y)
    (hH : ∀B,‖B‖<R→ContDiffAt ℝ 2 H B) (hF : ContDiff ℝ 2 F) (hC : ContDiff ℝ 2 C)
    (hnorm : ∀B,‖C B‖^2=2*F B)
    (hkin : ∀t∈Icc 0 (σ*β),∀B,‖B‖≤2*r→∀A,
      (β*q)*‖fderiv ℝ C B A‖^2≤fderiv ℝ (fderiv ℝ (fun X=>H X-t*F X)) B A A) :
    (∫B,Real.exp (σ*β*F B)
      ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-H B)))≤
      Real.exp (σ*Real.exp (2*σ/q)*((Fintype.card κ:ℝ)/(2*q)+(β/2)*
        ‖∫B,C B ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-H B))‖^2)):=by
  have hF0 (B) : 0≤F B:=by nlinarith only [hnorm B,sq_nonneg ‖C B‖]
  have he : F=fun B=>(1/2:ℝ)*‖C B‖^2:=by funext B;rw [hnorm];ring
  have hgrad (B A) : fderiv ℝ F B A=⟪C B,fderiv ℝ C B A⟫_ℝ:=by
    rw [he]
    exact fderiv_half_norm_sq C hC B A
  have hHc : ContinuousOn H (Metric.closedBall 0 r):=by
    intro B hB
    exact (hH B ((show ‖B‖≤r by simpa using hB).trans_lt (by linarith))).continuousAt.continuousWithinAt
  have hvar (t) (ht : t∈Icc 0 (σ*β)) :=euclideanBlock_variance_curvature hr hrR
    (fun B=>H B-t*F B) F (fun B hB=>(hH B hB).sub (contDiffAt_const.mul hF.contDiffAt)) hF
    (fderiv ℝ C) C (mul_pos hβ hq) (show (0:ℝ)≤2 by norm_num)
    (fun B _=>hF0 B) (fun B _ A=>hgrad B A) (fun B _=>(hnorm B).le) (hkin t ht)
  have hm0:=chart_exp_moment_of_variance hr H F hHc hF.continuous hF0
    (show 0≤2/(β*q) by positivity) (mul_nonneg hσ hβ.le) hvar
  have hrate : (2/(β*q))*(σ*β)=2*σ/q:=by field_simp
  rw [hrate] at hm0
  apply hm0.trans (Real.exp_le_exp.mpr ?_)
  have h0 (B) (hB : ‖B‖≤2*r) (A) :
      (β*q)*‖fderiv ℝ C B A‖^2≤fderiv ℝ (fderiv ℝ H) B A A:=by
    simpa only [zero_mul,sub_zero] using hkin 0 ⟨le_rfl,mul_nonneg hσ hβ.le⟩ B hB A
  have hm:=euclideanBlock_curvature_secondMoment_basis b hr hrR (mul_pos hβ hq) H C hH hC h0
  simp only [hnorm,integral_const_mul] at hm
  have hc : β*(∫B,F B ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-H B)))≤
      (Fintype.card κ:ℝ)/(2*q)+(β/2)*‖∫B,C B
        ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-H B))‖^2:=by
    apply (mul_le_mul_iff_left₀ (show 0<2*q by positivity)).mp
    convert! hm using 1
    · ring
    · field_simp
  have hmul:=mul_le_mul_of_nonneg_left hc (mul_nonneg hσ (Real.exp_pos (2*σ/q)).le)
  convert! hmul using 1
  ring

/-- Re-derive the source at this potential, rather than transport a bound from another scale.
The initial source mean is explicit and is not replaced by zero. -/
theorem selectedEnergy_exp_moment_of_tilted_kinetic
    {β q σ r R : ℝ} (hβ : 0<β) (hq : 0<q) (hσ : 0≤σ) (hr : 0<r) (hrR : 2*r<R)
    (n : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (H : Tangent n→ℝ)
    (hH : ∀B,‖B‖<R→ContDiffAt ℝ 2 H B)
    (hkin : ∀t∈Icc 0 (σ*β),∀B,‖B‖≤2*r→∀A,
      (β*q)*‖fderiv ℝ (selectedCurvature n V T) B A‖^2≤
        fderiv ℝ (fderiv ℝ (fun X=>H X-t*selectedEnergy n V T X)) B A A) :
    (∫B,Real.exp (σ*β*selectedEnergy n V T B)
      ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-H B)))≤
      Real.exp (σ*β*Real.exp (2*σ/q)*(∫B,selectedEnergy n V T B
        ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-H B)))) :=by
  have hrr : r<R:=by linarith
  have hHc : ContinuousOn H (Metric.closedBall 0 r):=by
    intro B hB
    exact (hH B ((show ‖B‖≤r by simpa using hB).trans_lt hrr)).continuousAt.continuousWithinAt
  have hF : ContDiff ℝ 2 (selectedEnergy n V T):=(contDiff_selectedEnergy n V T).of_le (by simp)
  have hh:=chart_exp_moment_of_variance hr H (selectedEnergy n V T) hHc hF.continuous
    (selectedEnergy_nonneg n V T) (show 0≤2/(β*q) by positivity) (mul_nonneg hσ hβ.le)
    (fun t ht=>selectedEnergy_variance_of_kinetic n V T hr hrR (mul_pos hβ hq)
      (fun B=>H B-t*selectedEnergy n V T B)
      (fun B hB=>(hH B hB).sub (contDiffAt_const.mul hF.contDiffAt)) (hkin t ht))
  have hrate : (2/(β*q))*(σ*β)=2*σ/q:=by field_simp
  rwa [hrate] at hh


/-- The source entropy is selected-rank sized plus the actual nonzero curvature mean cost. -/
theorem selectedEnergy_exp_moment_rank_mean
    {β q σ r R : ℝ} (hβ : 0<β) (hq : 0<q) (hσ : 0≤σ) (hr : 0<r) (hrR : 2*r<R)
    (n : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (H : Tangent n→ℝ)
    (hH : ∀B,‖B‖<R→ContDiffAt ℝ 2 H B)
    (hkin : ∀t∈Icc 0 (σ*β),∀B,‖B‖≤2*r→∀A,
      (β*q)*‖fderiv ℝ (selectedCurvature n V T) B A‖^2≤
        fderiv ℝ (fderiv ℝ (fun X=>H X-t*selectedEnergy n V T X)) B A A) :
    (∫B,Real.exp (σ*β*selectedEnergy n V T B)
      ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-H B)))≤
      Real.exp (σ*Real.exp (2*σ/q)*((2/q)*(T.card:ℝ)+(β/2)*
        ‖∫B,selectedCurvature n V T B
          ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-H B))‖^2)) :=by
  have hh:=chart_curvature_source_exp (stdOrthonormalBasis ℝ (CurvatureSpace n T))
    hβ hq hσ hr hrR H (selectedEnergy n V T) (selectedCurvature n V T) hH
    ((contDiff_selectedEnergy n V T).of_le (by simp))
    ((contDiff_selectedCurvature n V T).of_le (by simp)) (selectedCurvature_norm_sq n V T) hkin
  simp only [Fintype.card_fin,curvatureSpace_finrank,Nat.cast_mul,Nat.cast_ofNat] at hh
  convert! hh using 1
  congr 1
  ring

/-- The ratio is the actual sourced partition divided by the actual unsourced partition. -/
lemma selectedEnergy_exp_moment_eq_partition_ratio (n : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (H : Tangent n→ℝ) (r t : ℝ) :
    (∫B,Real.exp (t*selectedEnergy n V T B)
      ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-H B)))=
      (∫B in Metric.closedBall 0 r,Real.exp (-(H B-t*selectedEnergy n V T B)))/
        (∫B in Metric.closedBall 0 r,Real.exp (-H B)):=by
  rw [Mettapedia.ProbabilityTheory.LogConcave.integral_tilted_neg]
  congr 1
  apply setIntegral_congr_fun measurableSet_closedBall
  intro B _
  change Real.exp (t*selectedEnergy n V T B)*Real.exp (-H B)=
    Real.exp (-(H B-t*selectedEnergy n V T B))
  rw [←Real.exp_add]
  congr 1
  ring

/-- Uniform source entropy follows from a uniform current curvature mean cost. -/
theorem selectedEnergy_exp_moment_of_mean_bound
    {β q σ r R C₀ : ℝ} (hβ : 0<β) (hq : 0<q) (hσ : 0≤σ) (hr : 0<r) (hrR : 2*r<R)
    (n : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (H : Tangent n→ℝ)
    (hH : ∀B,‖B‖<R→ContDiffAt ℝ 2 H B)
    (hkin : ∀t∈Icc 0 (σ*β),∀B,‖B‖≤2*r→∀A,
      (β*q)*‖fderiv ℝ (selectedCurvature n V T) B A‖^2≤
        fderiv ℝ (fderiv ℝ (fun X=>H X-t*selectedEnergy n V T X)) B A A)
    (hmean : β*‖∫B,selectedCurvature n V T B
      ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-H B))‖^2≤C₀*(T.card:ℝ)) :
    (∫B,Real.exp (σ*β*selectedEnergy n V T B)
      ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-H B)))≤
      Real.exp ((σ*Real.exp (2*σ/q)*(2/q+C₀/2))*(T.card:ℝ)) :=by
  apply (selectedEnergy_exp_moment_rank_mean hβ hq hσ hr hrR n V T H hH hkin).trans
  apply Real.exp_le_exp.mpr
  have hm : (2/q)*(T.card:ℝ)+(β/2)*‖∫B,selectedCurvature n V T B
      ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-H B))‖^2≤
      (2/q+C₀/2)*(T.card:ℝ):=by linarith only [hmean]
  have hh:=mul_le_mul_of_nonneg_left hm (mul_nonneg hσ (Real.exp_pos (2*σ/q)).le)
  convert! hh using 1
  ring


/-! The actual positive-reference source retains all three quaternion rows. -/
open WilsonConditionalReference

abbrev ReferenceCurvatureSpace (n : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) :=
  PiLp 2 (fun _ : T×Option Bool=>ℍ)

def referenceCurvature (n j : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n)))
    (B : Tangent n) : ReferenceCurvatureSpace n T:=
  WithLp.toLp 2 (fun pc=>sourceRow n j V pc.1.val pc.2 B)

lemma contDiff_referenceCurvature (n j : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) :
    ContDiff ℝ ω (referenceCurvature n j V T):=by
  apply contDiff_piLp' 2
  intro pc
  exact contDiff_sourceRow n j V pc.1.val pc.2

lemma referenceCurvature_norm_sq (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B : Tangent n) :
    ‖referenceCurvature n j V T B‖^2=2*referenceEnergy n j V T B:=by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type,referenceEnergy_eq_sourceRows]
  change (∑p : T,∑c : Option Bool,‖sourceRow n j V p.val c B‖^2)=_
  rw [Finset.sum_coe_sort T (fun p=>∑c : Option Bool,‖sourceRow n j V p c B‖^2)]
  ring

lemma referenceCurvatureSpace_finrank (n : ℕ) (T : Finset (Plaquette 4 (doubleIndex n))) :
    Module.finrank ℝ (ReferenceCurvatureSpace n T)=12*T.card:=by
  rw [(PiLp.continuousLinearEquiv 2 ℝ (fun _ : T×Option Bool=>ℍ)).toLinearEquiv.finrank_eq,
    Module.finrank_pi_fintype]
  simp only [Quaternion.finrank_eq_four,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    Fintype.card_option,Fintype.card_bool,Fintype.card_coe,nsmul_eq_mul,Nat.cast_id]
  omega

lemma referenceEnergy_fderiv_curvature (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n) :
    fderiv ℝ (referenceEnergy n j V T) B A=
      ⟪referenceCurvature n j V T B,fderiv ℝ (referenceCurvature n j V T) B A⟫_ℝ:=by
  have he : referenceEnergy n j V T=fun B=>(1/2:ℝ)*‖referenceCurvature n j V T B‖^2:=by
    funext X
    rw [referenceCurvature_norm_sq]
    ring
  rw [he]
  exact fderiv_half_norm_sq _ ((contDiff_referenceCurvature n j V T).of_le (by simp)) B A

lemma referenceEnergy_hessian_curvature (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) (B A : Tangent n) :
    fderiv ℝ (fderiv ℝ (referenceEnergy n j V T)) B A A=
      ‖fderiv ℝ (referenceCurvature n j V T) B A‖^2+
        ⟪referenceCurvature n j V T B,fderiv ℝ (fderiv ℝ (referenceCurvature n j V T)) B A A⟫_ℝ:=by
  have he : referenceEnergy n j V T=fun B=>(1/2:ℝ)*‖referenceCurvature n j V T B‖^2:=by
    funext X
    rw [referenceCurvature_norm_sq]
    ring
  rw [he]
  exact hessian_half_norm_sq _ ((contDiff_referenceCurvature n j V T).of_le (by simp)) B A

theorem referenceEnergy_variance_of_kinetic (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) {r R k : ℝ} (hr : 0<r) (hrR : 2*r<R)
    (hk : 0<k) (H : Tangent n→ℝ)
    (hH : ∀B,‖B‖<R→ContDiffAt ℝ 2 H B)
    (hkin : ∀B,‖B‖≤2*r→∀A,
      k*‖fderiv ℝ (referenceCurvature n j V T) B A‖^2≤fderiv ℝ (fderiv ℝ H) B A A) :
    _root_.ProbabilityTheory.variance (referenceEnergy n j V T)
      ((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-H B))≤
      (2/k)*∫B,referenceEnergy n j V T B
        ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-H B)) :=by
  exact euclideanBlock_variance_curvature hr hrR H (referenceEnergy n j V T) hH
    ((contDiff_energy n j V T).of_le (by simp))
    (fderiv ℝ (referenceCurvature n j V T)) (referenceCurvature n j V T) hk (by norm_num)
    (fun B _=>by have hh:=referenceCurvature_norm_sq n j V T B;nlinarith only [hh,sq_nonneg ‖referenceCurvature n j V T B‖])
    (fun B _ A=>referenceEnergy_fderiv_curvature n j V T B A)
    (fun B _=>(referenceCurvature_norm_sq n j V T B).le) hkin

theorem referenceEnergy_mean_of_kinetic (n j : ℕ) (V : Field n)
    (T : Finset (Plaquette 4 (doubleIndex n))) {r R k : ℝ} (hr : 0<r) (hrR : 2*r<R)
    (hk : 0<k) (H : Tangent n→ℝ)
    (hH : ∀B,‖B‖<R→ContDiffAt ℝ 2 H B)
    (hkin : ∀B,‖B‖≤2*r→∀A,
      k*‖fderiv ℝ (referenceCurvature n j V T) B A‖^2≤fderiv ℝ (fderiv ℝ H) B A A) :
    k*(∫B,referenceEnergy n j V T B
      ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-H B)))≤
      6*(T.card:ℝ)+(k/2)*‖∫B,referenceCurvature n j V T B
        ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-H B))‖^2 :=by
  have hh:=euclideanBlock_curvature_secondMoment_basis
    (stdOrthonormalBasis ℝ (ReferenceCurvatureSpace n T)) hr hrR hk H (referenceCurvature n j V T) hH
    ((contDiff_referenceCurvature n j V T).of_le (by simp)) hkin
  simp only [referenceCurvature_norm_sq,integral_const_mul,Fintype.card_fin,referenceCurvatureSpace_finrank,
    Nat.cast_mul,Nat.cast_ofNat] at hh
  linarith only [hh]


/-- The same fresh source comparison for the actual nonlinear positive reference. -/
theorem referenceEnergy_exp_moment_rank_mean
    {β q σ r R : ℝ} (hβ : 0<β) (hq : 0<q) (hσ : 0≤σ) (hr : 0<r) (hrR : 2*r<R)
    (n j : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (H : Tangent n→ℝ)
    (hH : ∀B,‖B‖<R→ContDiffAt ℝ 2 H B)
    (hkin : ∀t∈Icc 0 (σ*β),∀B,‖B‖≤2*r→∀A,
      (β*q)*‖fderiv ℝ (referenceCurvature n j V T) B A‖^2≤
        fderiv ℝ (fderiv ℝ (fun X=>H X-t*referenceEnergy n j V T X)) B A A) :
    (∫B,Real.exp (σ*β*referenceEnergy n j V T B)
      ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-H B)))≤
      Real.exp (σ*Real.exp (2*σ/q)*((6/q)*(T.card:ℝ)+(β/2)*
        ‖∫B,referenceCurvature n j V T B
          ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-H B))‖^2)) :=by
  have hh:=chart_curvature_source_exp (stdOrthonormalBasis ℝ (ReferenceCurvatureSpace n T))
    hβ hq hσ hr hrR H (referenceEnergy n j V T) (referenceCurvature n j V T) hH
    ((contDiff_energy n j V T).of_le (by simp))
    ((contDiff_referenceCurvature n j V T).of_le (by simp)) (referenceCurvature_norm_sq n j V T) hkin
  simp only [Fintype.card_fin,referenceCurvatureSpace_finrank,Nat.cast_mul,Nat.cast_ofNat] at hh
  convert! hh using 1
  congr 1
  ring


/-- A uniform current mean cost gives fixed selected-source entropy for the positive reference. -/
theorem referenceEnergy_exp_moment_of_mean_bound
    {β q σ r R C₀ : ℝ} (hβ : 0<β) (hq : 0<q) (hσ : 0≤σ) (hr : 0<r) (hrR : 2*r<R)
    (n j : ℕ) (V : Field n) (T : Finset (Plaquette 4 (doubleIndex n))) (H : Tangent n→ℝ)
    (hH : ∀B,‖B‖<R→ContDiffAt ℝ 2 H B)
    (hkin : ∀t∈Icc 0 (σ*β),∀B,‖B‖≤2*r→∀A,
      (β*q)*‖fderiv ℝ (referenceCurvature n j V T) B A‖^2≤
        fderiv ℝ (fderiv ℝ (fun X=>H X-t*referenceEnergy n j V T X)) B A A)
    (hmean : β*‖∫B,referenceCurvature n j V T B
      ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-H B))‖^2≤C₀*(T.card:ℝ)) :
    (∫B,Real.exp (σ*β*referenceEnergy n j V T B)
      ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-H B)))≤
      Real.exp ((σ*Real.exp (2*σ/q)*(6/q+C₀/2))*(T.card:ℝ)) :=by
  apply (referenceEnergy_exp_moment_rank_mean hβ hq hσ hr hrR n j V T H hH hkin).trans
  apply Real.exp_le_exp.mpr
  have hm : (6/q)*(T.card:ℝ)+(β/2)*‖∫B,referenceCurvature n j V T B
      ∂((volume.restrict (Metric.closedBall 0 r)).tilted (fun B=>-H B))‖^2≤
      (6/q+C₀/2)*(T.card:ℝ):=by linarith only [hmean]
  have hh:=mul_le_mul_of_nonneg_left hm (mul_nonneg hσ (Real.exp_pos (2*σ/q)).le)
  convert! hh using 1
  ring

end Mettapedia.QuantumTheory.YangMills.WilsonCurvatureSource
