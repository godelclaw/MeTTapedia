/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentWard
import Mettapedia.ProbabilityTheory.LocalConvexity
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Haar score compensation for actual Wilson histories

For a smooth action relative to product SU(2) Haar, multiplying a linear
coordinate field by the normalized one-link Haar Jacobian gives a globally
smooth score correction. Integration by parts on the full logarithmic domain
proves its exact zero mean and covariance identity. The original probability
law and every field-dependent kernel normalizer remain unchanged.

The correction contributes twice the directional score derivative and its
own directional derivative to the mean contact. The resulting signed Hessian
is exactly the original mean contact minus score variance. A variance
reorganization alone therefore supplies no positive curvature reserve.

At the identity retained background, the actual normalized Wilson history
cost has a nonnegative Hessian. Its regularization by four thirds of counting
mass is strictly positive. The extra coefficient includes both the Haar
potential and the field divergence; it is not the selected-coordinate Haar
contact of two thirds. Global SU(2) conjugation makes the score's same-colour
quadratic blocks vanish. A finite-dimensional solve then cancels its complete
quadratic noise jet, for arbitrary source frames and nonnegative beta,alpha.
The correction has zero value and first jet, so the original linear noise
response remains explicit. The index j denotes j+1 exact eliminations with
common parameters, before any volume restriction.

The general positive-form construction in `QuadraticTrace` retains the
local diagonal traces. It cancels the complete quadratic source jet without
colour orthogonality or a zero action gradient, provided the full
regularized form is positive. Its constant and first response are explicit;
no uniform curved generated-law coefficient bound is inferred.

All-order smoothness here supplies genuine jets, not quantitative all-order
response bounds. No spatial or depth-uniform norm of the correction, curved
or winding-background comparison, full-law moment bound, nonlinear signed
reserve, running-coupling estimate or repeatable RG contract is inferred.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 512
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Classical Quaternion Topology ContDiff InnerProductSpace ENNReal NNReal

namespace Mettapedia.QuantumTheory.YangMills.WilsonHaarCompensation
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2HaarLaplace
open SU2WilsonAveragedStein SU2WilsonAveragedRelativeEntropy
open Mettapedia.ProbabilityTheory.LogConcave

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def amplitude (i : ι) (x : ι→Vector) : ℝ := (2*Real.pi^2)*haarJacobian (x i)

omit [DecidableEq ι] in
lemma contDiff_amplitude (i : ι) : ContDiff ℝ ω (amplitude i) := by
  unfold amplitude haarJacobian
  exact contDiff_const.mul (((contDiff_sinc_norm.pow 2).div_const (2*Real.pi^2)).comp (contDiff_apply ℝ (fun _ => Vector) i))

lemma productJacobian_single_derivative (i : ι) (u : Vector) (x : ι→Vector) :
    amplitude i x*fderiv ℝ (productJacobian (ι:=ι)) x (Pi.single i u)=
      fderiv ℝ (amplitude i) x (Pi.single i u)*productJacobian x := by
  let J (x : ι→Vector) := haarJacobian (x i)
  let R (x : ι→Vector) := ∏ k ∈ (Finset.univ : Finset ι).erase i,haarJacobian (x k)
  have hJ : ContDiff ℝ 1 J := by
    exact (((contDiff_sinc_norm.pow 2).div_const (2*Real.pi^2)).comp (contDiff_apply ℝ (fun _ => Vector) i)).of_le (by simp)
  have hR : ContDiff ℝ 1 R := by
    dsimp only [R]
    apply contDiff_prod
    intro k _
    exact (((contDiff_sinc_norm.pow 2).div_const (2*Real.pi^2)).comp (contDiff_apply ℝ (fun _ => Vector) k)).of_le (by simp)
  have he : (productJacobian (ι:=ι))=fun x=>J x*R x := by
    funext x
    exact (Finset.mul_prod_erase _ _ (mem_univ i)).symm
  have hz : fderiv ℝ R x (Pi.single i u)=0 := by
    let b : ι→Vector := Pi.single i u
    have heq : (fun t : ℝ=>R (x+t • b))=fun _ : ℝ=>R x := by
      funext t
      dsimp only [R]
      apply Finset.prod_congr rfl
      intro k hk
      simp only [b,Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne (Finset.mem_erase.mp hk).1,
        smul_zero,add_zero]
    have hr : HasDerivAt (fun t : ℝ=>x+t • b) (b) 0 := by
      convert! (hasDerivAt_const 0 x).add ((hasDerivAt_id (0:ℝ)).smul_const (b)) using 1; simp
    have hRx : HasFDerivAt R (fderiv ℝ R x) ((fun t : ℝ=>x+t • b) 0) := by
      simpa only [zero_smul,add_zero] using (hR.differentiable (by norm_num) x).hasFDerivAt
    have hh := hRx.comp_hasDerivAt 0 hr
    change HasDerivAt (fun t : ℝ=>R (x+t • b)) _ 0 at hh
    rw [heq] at hh
    exact hh.unique (hasDerivAt_const 0 (R x))
  have hA : fderiv ℝ (amplitude i) x=(2*Real.pi^2) • fderiv ℝ J x := by
    exact ((hJ.differentiable (by norm_num) x).hasFDerivAt.const_mul _).fderiv
  rw [he,fderiv_fun_mul (hJ.differentiable (by norm_num) x) (hR.differentiable (by norm_num) x)]
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,hz,mul_zero,zero_add,hA]
  dsimp only [amplitude,J]
  ring

def coordinateWeight (H : (ι→Vector)→ℝ) (x : ι→Vector) : ℝ :=
  Real.exp (-H x)*productJacobian x

def scoreCorrection (H c : (ι→Vector)→ℝ) (i : ι) (u : Vector) (x : ι→Vector) : ℝ :=
  amplitude i x*c x*fderiv ℝ H x (Pi.single i u)-
    2*c x*fderiv ℝ (amplitude i) x (Pi.single i u)-
      amplitude i x*fderiv ℝ c x (Pi.single i u)

lemma weighted_divergence (H c : (ι→Vector)→ℝ) (hH : ContDiff ℝ 1 H)
    (hc : ContDiff ℝ 1 c) (i : ι) (u : Vector) (x : ι→Vector) :
    fderiv ℝ (fun y=>coordinateWeight H y*amplitude i y*c y) x (Pi.single i u)=
      -coordinateWeight H x*scoreCorrection H c i u x := by
  have hA := ((contDiff_amplitude i).of_le (by simp : (1:ℕ∞ω)≤ω)).differentiable (by norm_num) x
  have hJ := (contDiff_productJacobian.of_le (by simp : (1:ℕ∞ω)≤ω)).differentiable (by norm_num) x
  have hE := ((hH.differentiable (by norm_num) x).hasFDerivAt.neg.exp)
  have hd := (((hE.mul hJ.hasFDerivAt).mul hA.hasFDerivAt).mul
    (hc.differentiable (by norm_num) x).hasFDerivAt).fderiv
  have h := congrArg (fun L : (ι→Vector)→L[ℝ] ℝ=>L (Pi.single i u)) hd
  simp only [_root_.add_apply,_root_.smul_apply,
    _root_.neg_apply,smul_eq_mul] at h
  change fderiv ℝ ((fun x=>Real.exp ((-H) x))*productJacobian*amplitude i*c) x (Pi.single i u)=_
  rw [h]
  dsimp only [coordinateWeight,scoreCorrection,Pi.mul_apply,Pi.neg_apply]
  have hh := productJacobian_single_derivative i u x
  linear_combination Real.exp (-H x)*c x*hh

lemma raw_scoreCorrection_identity (H c f : (ι→Vector)→ℝ)
    (hH : ContDiff ℝ 1 H) (hc : ContDiff ℝ 1 c) (hf : ContDiff ℝ 1 f)
    (i : ι) (u : Vector) :
    (∫ x in logDomain ι,coordinateWeight H x*(amplitude i x*c x*fderiv ℝ f x (Pi.single i u)))=
      ∫ x in logDomain ι,coordinateWeight H x*(f x*scoreCorrection H c i u x) := by
  let F (x : ι→Vector) := Real.exp (-H x)*amplitude i x*c x
  have hF : ContDiff ℝ 1 F := (hH.neg.exp.mul ((contDiff_amplitude i).of_le (by simp))).mul hc
  have he : (fun x=>F x*productJacobian x)=fun x=>coordinateWeight H x*amplitude i x*c x := by
    funext x
    dsimp only [F,coordinateWeight]
    ring
  have h := productHaar_ibp F f hF hf (Pi.single i u)
  have hl : (fun x=>(F x*productJacobian x)*fderiv ℝ f x (Pi.single i u))=
      (fun x=>coordinateWeight H x*(amplitude i x*c x*fderiv ℝ f x (Pi.single i u))) := by
    funext x
    dsimp only [F,coordinateWeight]
    ring
  rw [hl,he] at h
  simp_rw [weighted_divergence H c hH hc i u] at h
  rw [h,←integral_neg]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

omit [DecidableEq ι] in
def law (H : (ι→Vector)→ℝ) : Measure (ι→Vector) :=
  (Measure.pi (fun _ : ι=>logHaar)).tilted (fun x=>-H x)

omit [DecidableEq ι] in
lemma integral_law (H f : (ι→Vector)→ℝ) :
    (∫x,f x ∂law H)=
      (∫x in logDomain ι,coordinateWeight H x*f x)/
        (∫x in logDomain ι,coordinateWeight H x) := by
  rw [law,integral_tilted_neg]
  simp only [integral_pi_logHaar]
  congr 1
  · apply setIntegral_congr_fun measurableSet_logDomain
    intro x _
    dsimp only [coordinateWeight]
    ring
  · apply setIntegral_congr_fun measurableSet_logDomain
    intro x _
    dsimp only [coordinateWeight]
    ring

lemma scoreCorrection_identity (H c f : (ι→Vector)→ℝ)
    (hH : ContDiff ℝ 1 H) (hc : ContDiff ℝ 1 c) (hf : ContDiff ℝ 1 f)
    (i : ι) (u : Vector) :
    (∫x,amplitude i x*c x*fderiv ℝ f x (Pi.single i u) ∂law H)=
      ∫x,f x*scoreCorrection H c i u x ∂law H := by
  rw [integral_law,integral_law,raw_scoreCorrection_identity H c f hH hc hf i u]

lemma scoreCorrection_mean_zero (H c : (ι→Vector)→ℝ)
    (hH : ContDiff ℝ 1 H) (hc : ContDiff ℝ 1 c) (i : ι) (u : Vector) :
    (∫x,scoreCorrection H c i u x ∂law H)=0 := by
  have h := scoreCorrection_identity H c (fun _=>1) hH hc contDiff_const i u
  simpa only [fderiv_const_apply,_root_.zero_apply,mul_zero,integral_zero,one_mul] using h.symm

omit [DecidableEq ι] in
lemma law_probability (H : (ι→Vector)→ℝ) (hH : Continuous H) : IsProbabilityMeasure (law H) := by
  let ν : Measure (ι→Vector) := Measure.pi (fun _ : ι=>logHaar)
  have hs : ν.restrict (Metric.closedBall (0 : ι→Vector) Real.pi)=ν :=
    Measure.restrict_eq_self_of_ae_mem pi_logHaar_ae_closedBall
  change IsProbabilityMeasure (ν.tilted (fun x=>-H x))
  apply isProbabilityMeasure_tilted
  rw [←hs]
  exact hH.neg.rexp.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

omit [DecidableEq ι] in
lemma law_memLp (H f : (ι→Vector)→ℝ) (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp f p (law H) := by
  let ν : Measure (ι→Vector) := Measure.pi (fun _ : ι=>logHaar)
  have hs : ν.restrict (Metric.closedBall (0 : ι→Vector) Real.pi)=ν :=
    Measure.restrict_eq_self_of_ae_mem pi_logHaar_ae_closedBall
  change MemLp f p (ν.tilted (fun x=>-H x))
  rw [←hs]
  exact memLp_tilted_compact ν (fun x=>-H x) f hf (isCompact_closedBall _ _) p

lemma contDiff_scoreCorrection (H c : (ι→Vector)→ℝ)
    (hH : ContDiff ℝ 2 H) (hc : ContDiff ℝ 2 c) (i : ι) (u : Vector) :
    ContDiff ℝ 1 (scoreCorrection H c i u) := by
  have hA : ContDiff ℝ 2 (amplitude (ι:=ι) i) := (contDiff_amplitude i).of_le (by simp)
  have hDH : ContDiff ℝ 1 (fun x=>fderiv ℝ H x (Pi.single i u)) :=
    (hH.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hDc : ContDiff ℝ 1 (fun x=>fderiv ℝ c x (Pi.single i u)) :=
    (hc.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hDA : ContDiff ℝ 1 (fun x=>fderiv ℝ (amplitude i) x (Pi.single i u)) :=
    (hA.fderiv_right (by norm_num)).clm_apply contDiff_const
  unfold scoreCorrection
  exact (((hA.of_le (by norm_num)).mul (hc.of_le (by norm_num))).mul hDH).sub
    ((contDiff_const.mul (hc.of_le (by norm_num))).mul hDA) |>.sub
      ((hA.of_le (by norm_num)).mul hDc)

lemma scoreCorrection_covariance (H c f : (ι→Vector)→ℝ)
    (hH : ContDiff ℝ 2 H) (hc : ContDiff ℝ 2 c) (hf : ContDiff ℝ 1 f)
    (i : ι) (u : Vector) :
    _root_.ProbabilityTheory.covariance f (scoreCorrection H c i u) (law H)=
      ∫x,amplitude i x*c x*fderiv ℝ f x (Pi.single i u) ∂law H := by
  let : IsProbabilityMeasure (law H) := law_probability H hH.continuous
  rw [_root_.ProbabilityTheory.covariance_eq_sub (law_memLp H f hf.continuous 2)
    (law_memLp H _ (contDiff_scoreCorrection H c hH hc i u).continuous 2),
    scoreCorrection_mean_zero H c (hH.of_le (by norm_num)) (hc.of_le (by norm_num)) i u,
    mul_zero,sub_zero]
  exact (scoreCorrection_identity H c f (hH.of_le (by norm_num)) (hc.of_le (by norm_num)) hf i u).symm


section AmplitudeJets
open SU2WilsonAveragedSmallFieldHessian

omit [Fintype ι] [DecidableEq ι] in
lemma amplitude_zero (i : ι) : amplitude (ι:=ι) i 0=1 := by
  dsimp only [amplitude,haarJacobian]
  simp only [Pi.zero_apply,norm_zero,Real.sinc_zero,one_pow,one_div]
  field_simp

omit [Fintype ι] [DecidableEq ι] in
lemma amplitude_even (i : ι) (x : ι→Vector) : amplitude i (-x)=amplitude i x := by
  simp [amplitude,haarJacobian]

omit [DecidableEq ι] in
lemma amplitude_first_zero (i : ι) : fderiv ℝ (amplitude (ι:=ι) i) 0=0 := by
  let f:=amplitude (ι:=ι) i
  have hf : ContDiff ℝ 1 f :=(contDiff_amplitude i).of_le (by simp)
  have hd:=((hf.differentiable (by norm_num) (- (0 : ι→Vector))).hasFDerivAt.comp 0
    (hasFDerivAt_id (0 : ι→Vector)).neg).fderiv
  have he : (fun x : ι→Vector=>f (-x))=f:=funext (amplitude_even i)
  simp only [neg_zero] at hd
  change fderiv ℝ (fun x=>f (-x)) 0=(fderiv ℝ f 0).comp (-ContinuousLinearMap.id ℝ _) at hd
  rw [he] at hd
  ext B
  have hh:=congrArg (fun L : (ι→Vector)→L[ℝ] ℝ=>L B) hd
  simp only [ContinuousLinearMap.comp_apply,_root_.neg_apply,
    ContinuousLinearMap.id_apply,map_neg] at hh
  change fderiv ℝ f 0 B=0
  linarith

omit [DecidableEq ι] in
lemma amplitude_ray_second (i : ι) (B : ι→Vector) :
    deriv (deriv (fun t : ℝ=>amplitude i (t • B))) 0= -(2/3:ℝ)*‖B i‖^2 := by
  let f : ℝ→ℝ:=fun t=>amplitude i (t • B)
  have hf : ContDiff ℝ 2 f := (contDiff_amplitude i).comp (by fun_prop) |>.of_le (by simp)
  have hf0 : f 0=1 :=by simpa only [f,zero_smul] using amplitude_zero i
  have hf10 : deriv f 0=0 :=by
    rw [show deriv f 0=fderiv ℝ (amplitude i) ((0:ι→Vector)+(0:ℝ) • B) B from
      by simpa only [f,zero_add] using deriv_ray ((contDiff_amplitude i).differentiable (by simp)) 0 B 0]
    simp only [zero_smul,add_zero,amplitude_first_zero,_root_.zero_apply]
  have hdf : ContDiff ℝ 1 (deriv f):=hf.deriv'
  have hlog : deriv (Real.log ∘ f)=ᶠ[𝓝 (0:ℝ)] (fun t=>deriv f t/f t) :=by
    filter_upwards [hf.continuous.continuousAt.eventually_ne (show f 0≠0 by rw [hf0];norm_num)] with t ht
    exact ((hf.differentiable (by norm_num) t).hasDerivAt.log ht).deriv
  have hdlog:=(((hdf.differentiable (by norm_num) 0).hasDerivAt).div
    ((hf.differentiable (by norm_num) 0).hasDerivAt) (show f 0≠0 by rw [hf0];norm_num)).deriv
  have he : (Real.log ∘ f)=ᶠ[𝓝 (0:ℝ)]
      (fun t=>Real.log (2*Real.pi^2)-haarPotential (t • B i)) :=by
    have hc : Continuous (fun t : ℝ=>‖t • B i‖):=by fun_prop
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (show ‖(0:ℝ) • B i‖<Real.pi by simp [Real.pi_pos]))] with t ht
    dsimp only [Function.comp_def,f,amplitude,Pi.smul_apply,haarPotential]
    rw [Real.log_mul (by positivity : (2*Real.pi^2)≠0) (haarJacobian_pos ht).ne']
    ring
  have hh : deriv (deriv (Real.log ∘ f)) 0= -(2/3:ℝ)*‖B i‖^2 :=by
    rw [he.deriv.deriv_eq]
    rw [deriv_const_sub' (Real.log (2*Real.pi^2))]
    simpa only [deriv.fun_neg,WilsonCurrentWard.haarPotential_ray_second] using
      (show deriv (fun t=> -deriv (fun s : ℝ=>haarPotential (s • B i)) t) 0=
        -(2/3:ℝ)*‖B i‖^2 from by
          rw [deriv.fun_neg,WilsonCurrentWard.haarPotential_ray_second];ring)
  change deriv (fun t=>deriv f t/f t) 0=_ at hdlog
  rw [hlog.deriv_eq,hdlog,hf0,hf10] at hh
  simpa using hh

omit [DecidableEq ι] in
lemma amplitude_hessian (i : ι) (B C : ι→Vector) :
    fderiv ℝ (fderiv ℝ (amplitude i)) 0 B C= -(2/3:ℝ)*⟪B i,C i⟫_ℝ :=by
  have hf : ContDiff ℝ 2 (amplitude (ι:=ι) i):=(contDiff_amplitude i).of_le (by simp)
  have hr (D : ι→Vector) : fderiv ℝ (fderiv ℝ (amplitude i)) 0 D D= -(2/3:ℝ)*‖D i‖^2 :=by
    have hd :=deriv2_ray hf 0 D 0
    simp only [zero_add,zero_smul] at hd
    exact hd.symm.trans (amplitude_ray_second i D)
  have hh:=hr (B+C)
  have hs: fderiv ℝ (fderiv ℝ (amplitude i)) 0 C B=
      fderiv ℝ (fderiv ℝ (amplitude i)) 0 B C :=
    (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq _ _
  simp only [map_add,_root_.add_apply,Pi.add_apply,norm_add_sq_real,hs,hr] at hh
  linarith

lemma contDiff_scoreCorrection_all (H c : (ι→Vector)→ℝ)
    (hH : ContDiff ℝ ω H) (hc : ContDiff ℝ ω c) (i : ι) (u : Vector) :
    ContDiff ℝ ω (scoreCorrection H c i u) := by
  have hDH := (hH.fderiv_right (by simp)).clm_apply
    (by fun_prop : ContDiff ℝ ω (fun _ : ι→Vector=>Pi.single i u))
  have hDc := (hc.fderiv_right (by simp)).clm_apply
    (by fun_prop : ContDiff ℝ ω (fun _ : ι→Vector=>Pi.single i u))
  have hDA := ((contDiff_amplitude i).fderiv_right (by simp)).clm_apply
    (by fun_prop : ContDiff ℝ ω (fun _ : ι→Vector=>Pi.single i u))
  unfold scoreCorrection
  exact ((((contDiff_amplitude i).mul hc).mul hDH).sub
    ((contDiff_const.mul hc).mul hDA)).sub ((contDiff_amplitude i).mul hDc)

/-- Full Haar correction jets, including the diagonal divergence trace and action gradient. -/
lemma linear_scoreCorrection_full_jets (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (L : (ι→Vector)→L[ℝ] ℝ) (i : ι) (u : Vector) (B : ι→Vector) :
    scoreCorrection H L i u 0= -L (Pi.single i u) ∧
      fderiv ℝ (scoreCorrection H L i u) 0 B=L B*fderiv ℝ H 0 (Pi.single i u) ∧
      fderiv ℝ (fderiv ℝ (scoreCorrection H L i u)) 0 B B=
        2*L B*(fderiv ℝ (fderiv ℝ H) 0 B (Pi.single i u)+(4/3:ℝ)*⟪B i,u⟫_ℝ)+
          (2/3:ℝ)*L (Pi.single i u)*‖B i‖^2 :=by
  let a : (ι→Vector)→ℝ:=amplitude i
  let e : ι→Vector:=Pi.single i u
  have ha : ContDiff ℝ ω a:=contDiff_amplitude i
  have ha0 : a 0=1:=amplitude_zero i
  have hDa0 : fderiv ℝ a 0=0:=amplitude_first_zero i
  let D : (ι→Vector)→ℝ:=fun x=>fderiv ℝ H x e
  let A : (ι→Vector)→ℝ:=fun x=>fderiv ℝ a x e
  have ha2 : ContDiff ℝ 2 a:=ha.of_le (by simp)
  have hD : ContDiff ℝ 2 D:=((hH.fderiv_right (by simp : (ω:ℕ∞ω)+1≤ω)).clm_apply contDiff_const).of_le (by simp)
  have hA : ContDiff ℝ 2 A:=((ha.fderiv_right (by simp : (ω:ℕ∞ω)+1≤ω)).clm_apply contDiff_const).of_le (by simp)
  have he : scoreCorrection H L i u=fun x=>((a x*L x)*D x+(-2)*(L x*A x))+(-L e)*a x:=by
    funext x
    dsimp [scoreCorrection,D,A,a,e]
    rw [ContinuousLinearMap.fderiv]
    ring
  have hA0 : A 0=0:=by simp only [A,hDa0,_root_.zero_apply]
  have hAD : fderiv ℝ A 0 B=fderiv ℝ (fderiv ℝ a) 0 B e:=
    fderiv_directional a ha2 0 B e
  have hDD : fderiv ℝ D 0 B=fderiv ℝ (fderiv ℝ H) 0 B e:=
    fderiv_directional H (hH.of_le (by simp)) 0 B e
  have hlin : fderiv ℝ (fderiv ℝ (fun x : ι→Vector=>L x)) 0 B B=0:=by
    have he : fderiv ℝ (fun x : ι→Vector=>L x)=(fun _ : ι→Vector=>L):=funext (fun x=>L.fderiv)
    rw [he]
    simp only [fderiv_const_apply,_root_.zero_apply]
  rw [he]
  refine ⟨by simp only [map_zero,ha0,mul_zero,zero_mul,zero_add,mul_one,e],?_,?_⟩
  · rw [fderiv_add_apply _ _
      ((((ha2.mul L.contDiff).mul hD).add (contDiff_const.mul (L.contDiff.mul hA))).of_le (by norm_num))
      ((contDiff_const.mul ha2).of_le (by norm_num)),
      fderiv_add_apply _ _ (((ha2.mul L.contDiff).mul hD).of_le (by norm_num))
        ((contDiff_const.mul (L.contDiff.mul hA)).of_le (by norm_num)),
      fderiv_mul_apply _ _ ((ha2.mul L.contDiff).of_le (by norm_num)) (hD.of_le (by norm_num)),
      fderiv_mul_apply _ _ contDiff_const ((L.contDiff.mul hA).of_le (by norm_num)),
      fderiv_mul_apply _ _ L.contDiff (hA.of_le (by norm_num)),
      fderiv_mul_apply _ _ contDiff_const (ha2.of_le (by norm_num)),
      fderiv_mul_apply _ _ (ha2.of_le (by norm_num)) L.contDiff]
    simp only [map_zero,ha0,hDa0,hA0,ContinuousLinearMap.fderiv,fderiv_const_apply,
      _root_.zero_apply,mul_zero,zero_mul,zero_add,add_zero,one_mul]
    exact mul_comm _ _
  · rw [hessian_add _ _
      (((ha2.mul L.contDiff).mul hD).add (contDiff_const.mul (L.contDiff.mul hA)))
      (contDiff_const.mul ha2),
      hessian_add _ _ ((ha2.mul L.contDiff).mul hD) (contDiff_const.mul (L.contDiff.mul hA)),
      hessian_const_mul _ _ (L.contDiff.mul hA),hessian_const_mul _ _ ha2,
      hessian_mul _ _ (ha2.mul L.contDiff) hD,hessian_mul _ _ L.contDiff hA,
      hessian_mul _ _ ha2 L.contDiff,
      fderiv_mul_apply _ _ (ha2.of_le (by norm_num)) L.contDiff]
    simp only [map_zero,ha0,hDa0,hA0,ContinuousLinearMap.fderiv,
      _root_.zero_apply,mul_zero,zero_mul,zero_add,add_zero,one_mul,hAD,hDD,hlin,a,e,amplitude_hessian,Pi.single_eq_same,real_inner_self_eq_norm_sq]
    ring


lemma linear_scoreCorrection_jets (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (hzero : fderiv ℝ H 0=0) (L : (ι→Vector)→L[ℝ] ℝ) (i : ι) (u : Vector)
    (hL : L (Pi.single i u)=0) (B : ι→Vector) :
    scoreCorrection H L i u 0=0 ∧ fderiv ℝ (scoreCorrection H L i u) 0=0 ∧
      fderiv ℝ (fderiv ℝ (scoreCorrection H L i u)) 0 B B=
        2*L B*(fderiv ℝ (fderiv ℝ H) 0 B (Pi.single i u)+(4/3:ℝ)*⟪B i,u⟫_ℝ) :=by
  have hh:=linear_scoreCorrection_full_jets H hH L i u B
  refine ⟨?_,?_,?_⟩
  · simpa only [hL,neg_zero] using hh.1
  · ext D
    simpa only [hzero,_root_.zero_apply,mul_zero] using
      (linear_scoreCorrection_full_jets H hH L i u D).2.1
  · simpa only [hL,mul_zero,zero_mul,add_zero] using hh.2.2

end AmplitudeJets

section ColourScores
open WilsonCycleResponse

def axisField (k : Fin 3) (b : ι→ℝ) : ι→Vector:=
  fun l=>b l • EuclideanSpace.basisFun (Fin 3) ℝ k

omit [Fintype ι] [DecidableEq ι] in
lemma axisField_halfTurn (i k : Fin 3) (b : ι→ℝ) :
    piHalfTurn i (axisField k b)=axisSign i k • axisField k b :=by
  ext l r
  by_cases hr:r=k
  · subst r;simp [piHalfTurn_apply,halfTurn_apply,axisField,EuclideanSpace.basisFun_apply,mul_comm]
  · simp [piHalfTurn_apply,halfTurn_apply,axisField,EuclideanSpace.basisFun_apply,hr]

lemma odd_hessian_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E→ℝ) (hf : ContDiff ℝ 2 f) (hodd : ∀x,f (-x)= -f x) (B C : E) :
    fderiv ℝ (fderiv ℝ f) 0 B C=0 :=by
  have h:=hessian_comp_linear_apply f hf (-ContinuousLinearMap.id ℝ E) 0 B C
  have he : (fun x : E=>f ((-ContinuousLinearMap.id ℝ E) x))=(fun x=>(-1:ℝ)*f x) :=by
    funext x
    simpa only [_root_.neg_apply,ContinuousLinearMap.id_apply,neg_one_mul] using hodd x
  rw [he,hessian_const_mul (-1) f hf] at h
  simp only [_root_.neg_apply,ContinuousLinearMap.id_apply,neg_zero,map_neg,neg_neg,neg_one_mul] at h
  linarith

omit [Fintype ι] [DecidableEq ι] in
lemma axisField_neg (i : Fin 3) (b : ι→ℝ) : axisField i (-b)= -axisField i b :=by
  funext l
  simp only [axisField,Pi.neg_apply,neg_smul]

end ColourScores

section LinearCorrection
open Mettapedia.ProbabilityTheory.LocalConvexity

def axisFieldL (k : Fin 3) : (ι→ℝ)→L[ℝ] (ι→Vector):=LinearMap.toContinuousLinearMap
    {toFun:=axisField k
     map_add':=by intro x y;funext l;simp [axisField,add_smul]
     map_smul':=by intro t x;funext l;simp [axisField,smul_smul]}

omit [DecidableEq ι] in
lemma axisFieldL_apply (k : Fin 3) (b : ι→ℝ) : axisFieldL k b=axisField k b:=rfl

omit [Fintype ι] [DecidableEq ι] in
lemma axisField_sum (B : ι→Vector) : (∑ k : Fin 3,axisField k (fun l=>B l k))=B :=by
  ext l r
  simp [axisField,EuclideanSpace.basisFun_apply,Pi.single_apply]

omit [DecidableEq ι] in
lemma axisFieldL_injective (k : Fin 3) : Function.Injective (axisFieldL (ι:=ι) k) :=by
  intro a b h
  funext l
  have hh:=congrArg (fun B : ι→Vector=>B l k) h
  simpa [axisFieldL_apply,axisField,EuclideanSpace.basisFun_apply] using hh

def massPairL : (ι→Vector)→L[ℝ] (ι→Vector)→L[ℝ] ℝ:=LinearMap.toContinuousLinearMap
    {toFun:=fun B=>∑i,(innerSL ℝ (B i)).comp (ContinuousLinearMap.proj i)
     map_add':=by intro B C;ext D;simp [Finset.sum_add_distrib]
     map_smul':=by intro t B;ext D;simp [Finset.mul_sum]}

omit [DecidableEq ι] in
lemma massPairL_apply (B C : ι→Vector) : massPairL B C=∑i,⟪B i,C i⟫_ℝ :=by
  simp [massPairL]

omit [DecidableEq ι] in
lemma massPairL_self (B : ι→Vector) : massPairL B B=mass B :=by
  simp only [massPairL_apply,real_inner_self_eq_norm_sq,mass]

def restrictForm (K : (ι→Vector)→L[ℝ] (ι→Vector)→L[ℝ] ℝ) (k : Fin 3) :
    (ι→ℝ)→L[ℝ] (ι→ℝ)→L[ℝ] ℝ:=LinearMap.toContinuousLinearMap
    {toFun:=fun b=>(K (axisFieldL k b)).comp (axisFieldL k)
     map_add':=by intro b c;ext d;simp
     map_smul':=by intro t b;ext d;simp}

omit [DecidableEq ι] in
lemma restrictForm_apply (K : (ι→Vector)→L[ℝ] (ι→Vector)→L[ℝ] ℝ) (k : Fin 3) (b c : ι→ℝ) :
    restrictForm K k b c=K (axisField k b) (axisField k c):=rfl

lemma exists_solve_operator {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (K : F→L[ℝ] F→L[ℝ] ℝ)
    (hpos : ∀v : F,v≠0→0<K v v) :
    ∃L : (F→L[ℝ] ℝ)→L[ℝ] F,∀ f w,K (L f) w=f w :=by
  let B : LinearMap.BilinForm ℝ F :=
    {toFun:=fun v=>(K v).toLinearMap
     map_add':=by intro v w;ext z;simp
     map_smul':=by intro c v;ext z;simp}
  have hB : B.Nondegenerate:=by
    constructor <;> intro v hv <;> by_contra hn
    · exact (ne_of_gt (hpos v hn)) (hv v)
    · exact (ne_of_gt (hpos v hn)) (hv v)
  let L : (F→L[ℝ] ℝ)→L[ℝ] F:=LinearMap.toContinuousLinearMap
    {toFun:=fun f=>(B.toDual hB).symm f.toLinearMap
     map_add':=by intro f g;exact map_add _ _ _
     map_smul':=by intro t f;exact map_smul _ _ _}
  refine ⟨L,?_⟩
  intro f w
  exact LinearMap.BilinForm.apply_toDual_symm_apply (B:=B) (hB:=hB) f.toLinearMap w

omit [DecidableEq ι] in
lemma exists_colour_correction (K Q : (ι→Vector)→L[ℝ] (ι→Vector)→L[ℝ] ℝ)
    (hpos : ∀v : ι→Vector,v≠0→0<K v v)
    (hQ : ∀k (b c : ι→ℝ),Q (axisField k b) (axisField k c)=0)
    (k : Fin 3) :
    ∃C : (ι→Vector)→L[ℝ] (ι→ℝ),
      (∀B c,K (axisField k (C B)) (axisField k c)= -(1/2:ℝ)*Q B (axisField k c)) ∧
      (∀b : ι→ℝ,C (axisField k b)=0) :=by
  have hK : ∀v : ι→ℝ,v≠0→0<restrictForm K k v v :=by
    intro v hv
    apply hpos
    intro hh
    exact hv ((axisFieldL_injective k) (by simpa only [map_zero] using hh))
  obtain ⟨L,hL⟩:=exists_solve_operator (restrictForm K k) hK
  let A : (ι→Vector)→L[ℝ] ((ι→ℝ)→L[ℝ] ℝ):=LinearMap.toContinuousLinearMap
    {toFun:=fun B=>(-(1/2:ℝ)) • ((Q B).comp (axisFieldL k))
     map_add':=by intro B C;ext d;simp
     map_smul':=by intro t B;ext d;simp [mul_left_comm]}
  refine ⟨L.comp A,?_,?_⟩
  · intro B c
    exact hL (A B) c
  · intro b
    have hz : A (axisField k b)=0 :=by
      ext c
      change -(1/2:ℝ)*Q (axisField k b) (axisField k c)=0
      rw [hQ,mul_zero]
    change L (A (axisField k b))=0
    rw [hz,map_zero]

omit [Fintype ι] [DecidableEq ι] in
/-- Per-colour force equations imply the full quadratic cancellation. -/
lemma quadratic_correction_balance
    (K Q : (ι→Vector)→L[ℝ] (ι→Vector)→L[ℝ] ℝ)
    (hKsym : ∀B C,K B C=K C B)
    (hKoff : ∀i k : Fin 3,i≠k→∀b c : ι→ℝ,K (axisField i b) (axisField k c)=0)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ))
    (hC : ∀k B c,K (axisField k (C k B)) (axisField k c)= -(1/2:ℝ)*Q B (axisField k c))
    (B : ι→Vector) : 2*(∑k : Fin 3,K B (axisField k (C k B)))= -Q B B :=by
  have hforce (k : Fin 3) : K B (axisField k (C k B))= -(1/2:ℝ)*Q B (axisField k (fun l=>B l k)) :=by
    rw [hKsym]
    have he : K (axisField k (C k B)) B=
        K (axisField k (C k B)) (axisField k (fun l=>B l k)) :=by
      calc
        _ = K (axisField k (C k B)) (∑l : Fin 3,axisField l (fun x=>B x l)) :=
          congrArg (K (axisField k (C k B))) (axisField_sum B).symm
        _ = _ :=by
          rw [map_sum]
          apply Finset.sum_eq_single k
          · intro l _ hl
            exact hKoff k l (Ne.symm hl) _ _
          · simp
    rw [he]
    exact hC k B (fun l=>B l k)
  have hsum : (∑k : Fin 3,Q B (axisField k (fun l=>B l k)))=Q B B :=by
    rw [←map_sum,axisField_sum]
  simp_rw [hforce]
  rw [←Finset.mul_sum,hsum]
  ring

omit [DecidableEq ι] in
lemma exists_quadratic_correction (K Q : (ι→Vector)→L[ℝ] (ι→Vector)→L[ℝ] ℝ)
    (hpos : ∀v : ι→Vector,v≠0→0<K v v)
    (hKsym : ∀B C,K B C=K C B)
    (hKoff : ∀i k : Fin 3,i≠k→∀b c : ι→ℝ,K (axisField i b) (axisField k c)=0)
    (hQ : ∀k (b c : ι→ℝ),Q (axisField k b) (axisField k c)=0) :
    ∃C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ),
      (∀k b,C k (axisField k b)=0) ∧
      (∀B,2*(∑k : Fin 3,K B (axisField k (C k B)))= -Q B B) :=by
  choose C hC hzero using fun k=>exists_colour_correction K Q hpos hQ k
  exact ⟨C,hzero,quadratic_correction_balance K Q hKsym hKoff C hC⟩

def coefficient (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (k : Fin 3) (i : ι) :
    (ι→Vector)→L[ℝ] ℝ :=(ContinuousLinearMap.proj i).comp (C k)

def quadraticCorrection (H : (ι→Vector)→ℝ) (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ))
    (B : ι→Vector) : ℝ :=
  ∑k : Fin 3,∑i : ι,scoreCorrection H (coefficient C k i) i (EuclideanSpace.basisFun (Fin 3) ℝ k) B

lemma contDiff_quadraticCorrection (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) : ContDiff ℝ ω (quadraticCorrection H C) :=by
  apply ContDiff.sum
  intro k _
  apply ContDiff.sum
  intro i _
  exact contDiff_scoreCorrection_all H (coefficient C k i) hH (coefficient C k i).contDiff _ _

omit [Fintype ι] in
lemma coefficient_axis_zero (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ))
    (hC : ∀k b,C k (axisField k b)=0) (k : Fin 3) (i : ι) :
    coefficient C k i (Pi.single i (EuclideanSpace.basisFun (Fin 3) ℝ k))=0 :=by
  have he : (Pi.single i (EuclideanSpace.basisFun (Fin 3) ℝ k) : ι→Vector)=axisField k (Pi.single i 1) :=by
    funext l
    by_cases hl:l=i
    · subst l;simp [axisField]
    · simp [Pi.single_eq_of_ne hl,axisField]
  change C k (Pi.single i (EuclideanSpace.basisFun (Fin 3) ℝ k)) i=0
  rw [he,hC,Pi.zero_apply]

lemma axisField_eq_sum_single (k : Fin 3) (b : ι→ℝ) :
    axisField k b=(∑i : ι,b i • Pi.single i (EuclideanSpace.basisFun (Fin 3) ℝ k)) :=by
  funext l
  simp [axisField,Finset.sum_apply,Pi.single_apply]

lemma hessian_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : Type*} [Fintype κ] (f : κ→E→ℝ) (hf : ∀i,ContDiff ℝ 2 (f i)) (x B C : E) :
    fderiv ℝ (fderiv ℝ (fun x=>∑i,f i x)) x B C=
      ∑i,fderiv ℝ (fderiv ℝ (f i)) x B C :=by
  have hh (s : Finset κ) : fderiv ℝ (fderiv ℝ (fun x=>∑i∈s,f i x)) x B C=
      ∑i∈s,fderiv ℝ (fderiv ℝ (f i)) x B C :=by
    classical
    induction s using Finset.induction_on with
    | empty=>simp
    | @insert i s hi ih=>
      simp only [Finset.sum_insert hi]
      rw [hessian_add _ _ (hf i) (ContDiff.sum (fun i _=>hf i)),ih]
  exact hh Finset.univ

lemma quadraticCorrection_jets (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (hzero : fderiv ℝ H 0=0) (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ))
    (hC : ∀k b,C k (axisField k b)=0) (B : ι→Vector) :
    quadraticCorrection H C 0=0 ∧ fderiv ℝ (quadraticCorrection H C) 0=0 ∧
      fderiv ℝ (fderiv ℝ (quadraticCorrection H C)) 0 B B=
        2*(∑k : Fin 3,(fderiv ℝ (fderiv ℝ H) 0+(4/3:ℝ) • (massPairL (ι:=ι))) B (axisField k (C k B))) :=by
  have hjet (k : Fin 3) (i : ι) :=linear_scoreCorrection_jets H hH hzero (coefficient C k i) i
    (EuclideanSpace.basisFun (Fin 3) ℝ k) (coefficient_axis_zero C hC k i) B
  have hdiff (k : Fin 3) (i : ι) : ContDiff ℝ 2
      (scoreCorrection H (coefficient C k i) i (EuclideanSpace.basisFun (Fin 3) ℝ k)) :=
    (contDiff_scoreCorrection_all H _ hH (coefficient C k i).contDiff _ _).of_le (by simp)
  refine ⟨?_,?_,?_⟩
  · dsimp only [quadraticCorrection]
    simp only [(hjet _ _).1,Finset.sum_const_zero]
  · unfold quadraticCorrection
    rw [fderiv_fun_sum (fun k _=>
      ((ContDiff.sum (s:=Finset.univ) (fun i _=>hdiff k i)).differentiable (by norm_num) (0 : ι→Vector)))]
    have hd2 (k : Fin 3) : fderiv ℝ
        (fun x=>∑i,scoreCorrection H (coefficient C k i) i (EuclideanSpace.basisFun (Fin 3) ℝ k) x) 0=0 :=by
      rw [fderiv_fun_sum (fun i _=>(hdiff k i).differentiable (by norm_num) (0 : ι→Vector))]
      simp only [(hjet _ _).2.1,Finset.sum_const_zero]
    simp only [hd2,Finset.sum_const_zero]
  · unfold quadraticCorrection
    rw [hessian_sum _ (fun k=>ContDiff.sum (fun i _=>hdiff k i))]
    simp_rw [hessian_sum _ (hdiff _)]
    simp_rw [(hjet _ _).2.2]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [axisField_eq_sum_single,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul,
      massPairL_apply,coefficient,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]
    have he : (∑l,⟪B l,(Pi.single i (EuclideanSpace.basisFun (Fin 3) ℝ k) : ι→Vector) l⟫_ℝ)=
        ⟪B i,EuclideanSpace.basisFun (Fin 3) ℝ k⟫_ℝ :=by
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hl;rw [Pi.single_eq_of_ne hl];simp
      · simp
    rw [he]
    ring

def regularizedForm (H : (ι→Vector)→ℝ) : (ι→Vector)→L[ℝ] (ι→Vector)→L[ℝ] ℝ:=
  fderiv ℝ (fderiv ℝ H) 0+(4/3:ℝ) • (massPairL (ι:=ι))

omit [DecidableEq ι] in
lemma regularizedForm_pos (H : (ι→Vector)→ℝ)
    (hH : ∀B : ι→Vector,0≤fderiv ℝ (fderiv ℝ H) 0 B B)
    (B : ι→Vector) (hB : B≠0) : 0<regularizedForm H B B :=by
  have hp:= (mass_pos_iff B).mpr hB
  simp only [regularizedForm,_root_.add_apply,_root_.smul_apply,smul_eq_mul,massPairL_self]
  linarith only [hH B,hp]

omit [DecidableEq ι] in
lemma regularizedForm_symm (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ 2 H) (B C : ι→Vector) :
    regularizedForm H B C=regularizedForm H C B :=by
  have hs: fderiv ℝ (fderiv ℝ H) 0 B C=fderiv ℝ (fderiv ℝ H) 0 C B :=
    (hH.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq _ _
  simp only [regularizedForm,_root_.add_apply,_root_.smul_apply,smul_eq_mul,massPairL_apply,hs]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  exact real_inner_comm _ _

omit [DecidableEq ι] in
lemma regularizedForm_orthogonal_axes (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ 2 H)
    (hinv : ∀i a,H (piHalfTurn i a)=H a) (i k : Fin 3) (hik : i≠k) (b c : ι→ℝ) :
    regularizedForm H (axisField i b) (axisField k c)=0 :=by
  have hh:=WilsonCurrentWard.hessian_orthogonal_axes H hH hinv i k hik b c
  simp only [regularizedForm,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  change fderiv ℝ (fderiv ℝ H) 0 (axisField i b) (axisField k c)+
    (4/3:ℝ)*massPairL (axisField i b) (axisField k c)=0
  change fderiv ℝ (fderiv ℝ H) 0 (axisField i b) (axisField k c)=0 at hh
  rw [hh]
  simp [massPairL_apply,axisField,inner_smul_left,inner_smul_right,
    EuclideanSpace.inner_single_left,EuclideanSpace.basisFun_apply,hik]

lemma exists_score_quadratic_normalForm (H f : (ι→Vector)→ℝ)
    (hH : ContDiff ℝ ω H) (hf : ContDiff ℝ 2 f) (hzero : fderiv ℝ H 0=0)
    (hPSD : ∀B : ι→Vector,0≤fderiv ℝ (fderiv ℝ H) 0 B B)
    (hinv : ∀i a,H (piHalfTurn i a)=H a)
    (hQ : ∀k (b c : ι→ℝ),fderiv ℝ (fderiv ℝ f) 0 (axisField k b) (axisField k c)=0) :
    ∃C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ),
      (∀k b,C k (axisField k b)=0) ∧
      quadraticCorrection H C 0=0 ∧ fderiv ℝ (quadraticCorrection H C) 0=0 ∧
      (∀B : ι→Vector,fderiv ℝ (fderiv ℝ (f+quadraticCorrection H C)) 0 B B=0) :=by
  have h2:ContDiff ℝ 2 H:=hH.of_le (by simp)
  obtain ⟨C,hC,he⟩:=exists_quadratic_correction (regularizedForm H) (fderiv ℝ (fderiv ℝ f) 0)
    (regularizedForm_pos H hPSD) (regularizedForm_symm H h2)
    (regularizedForm_orthogonal_axes H h2 hinv) hQ
  have hj (B : ι→Vector):=quadraticCorrection_jets H hH hzero C hC B
  refine ⟨C,hC,(hj 0).1,(hj 0).2.1,?_⟩
  intro B
  change fderiv ℝ (fderiv ℝ (fun x=>f x+quadraticCorrection H C x)) 0 B B=0
  rw [hessian_add _ _ hf ((contDiff_quadraticCorrection H hH C).of_le (by simp)),(hj B).2.2]
  change fderiv ℝ (fderiv ℝ f) 0 B B+2*(∑k,regularizedForm H B (axisField k (C k B)))=0
  rw [he]
  ring

def fieldDerivative (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) (f : (ι→Vector)→ℝ) (B : ι→Vector) : ℝ :=
  ∑k : Fin 3,∑i : ι,amplitude i B*coefficient C k i B*
    fderiv ℝ f B (Pi.single i (EuclideanSpace.basisFun (Fin 3) ℝ k))

lemma continuous_fieldDerivative (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ))
    (f : (ι→Vector)→ℝ) (hf : ContDiff ℝ 1 f) : Continuous (fieldDerivative C f) :=by
  apply continuous_finsetSum
  intro k _
  apply continuous_finsetSum
  intro i _
  exact (((contDiff_amplitude i).continuous.mul (coefficient C k i).continuous).mul
    ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const))

lemma quadraticCorrection_covariance (H f : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (hf : ContDiff ℝ 1 f) (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) :
    _root_.ProbabilityTheory.covariance f (quadraticCorrection H C) (law H)=
      ∫B,fieldDerivative C f B ∂law H :=by
  let : IsProbabilityMeasure (law H):=law_probability H hH.continuous
  have hUi (k : Fin 3) (i : ι) : ContDiff ℝ 1
      (scoreCorrection H (coefficient C k i) i (EuclideanSpace.basisFun (Fin 3) ℝ k)):=
    (contDiff_scoreCorrection_all H _ hH (coefficient C k i).contDiff _ _).of_le (by simp)
  have hU (k : Fin 3) : ContDiff ℝ 1
      (fun x=>∑i,scoreCorrection H (coefficient C k i) i (EuclideanSpace.basisFun (Fin 3) ℝ k) x):=
    ContDiff.sum (fun i _=>hUi k i)
  have hF:=law_memLp H f hf.continuous 2
  unfold quadraticCorrection
  rw [_root_.ProbabilityTheory.covariance_fun_sum_right (fun k=>law_memLp H _ (hU k).continuous 2) hF]
  simp_rw [_root_.ProbabilityTheory.covariance_fun_sum_right
    (fun i=>law_memLp H _ (hUi _ i).continuous 2) hF]
  have hc (k : Fin 3) (i : ι) :
      _root_.ProbabilityTheory.covariance f
        (scoreCorrection H (coefficient C k i) i (EuclideanSpace.basisFun (Fin 3) ℝ k)) (law H)=
      ∫B,amplitude i B*coefficient C k i B*
        fderiv ℝ f B (Pi.single i (EuclideanSpace.basisFun (Fin 3) ℝ k)) ∂law H :=
    scoreCorrection_covariance H (coefficient C k i) f
      (hH.of_le (by simp : (2:ℕ∞ω)≤ω)) (coefficient C k i).contDiff hf i _
  simp_rw [hc]
  unfold fieldDerivative
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [integral_finsetSum]
    intro i _
    apply (law_memLp H _ _ 1).integrable (by norm_num)
    exact ((contDiff_amplitude i).continuous.mul (coefficient C k i).continuous).mul
      ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  intro k _
  apply (law_memLp H _ _ 1).integrable (by norm_num)
  apply continuous_finsetSum
  intro i _
  exact ((contDiff_amplitude i).continuous.mul (coefficient C k i).continuous).mul
    ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const)

lemma quadraticCorrection_mean_zero (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) : (∫B,quadraticCorrection H C B ∂law H)=0 :=by
  let : IsProbabilityMeasure (law H):=law_probability H hH.continuous
  have hUi (k : Fin 3) (i : ι) : Integrable
      (scoreCorrection H (coefficient C k i) i (EuclideanSpace.basisFun (Fin 3) ℝ k)) (law H):=
    (law_memLp H _ (contDiff_scoreCorrection_all H _ hH (coefficient C k i).contDiff _ _).continuous 1).integrable (by norm_num)
  have hmean (k : Fin 3) (i : ι) : (∫B,scoreCorrection H (coefficient C k i) i
      (EuclideanSpace.basisFun (Fin 3) ℝ k) B ∂law H)=0:=
    scoreCorrection_mean_zero H (coefficient C k i)
      (hH.of_le (by simp : (1:ℕ∞ω)≤ω)) (coefficient C k i).contDiff i _
  unfold quadraticCorrection
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro k _
    rw [integral_finsetSum Finset.univ (fun i _=>hUi k i)]
    simp only [hmean,Finset.sum_const_zero]
  intro k _
  apply (law_memLp H _ _ 1).integrable (by norm_num)
  exact (ContDiff.sum (s:=Finset.univ) (fun i _=>
    contDiff_scoreCorrection_all H _ hH (coefficient C k i).contDiff _ _)).continuous

lemma corrected_quadratic_covariance (H f : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (hf : ContDiff ℝ 1 f) (C : Fin 3→(ι→Vector)→L[ℝ] (ι→ℝ)) :
    _root_.ProbabilityTheory.covariance f f (law H)=
      _root_.ProbabilityTheory.covariance (f+quadraticCorrection H C) (f+quadraticCorrection H C) (law H)-
        2*(∫B,fieldDerivative C f B ∂law H)-
          (∫B,fieldDerivative C (quadraticCorrection H C) B ∂law H) :=by
  let : IsProbabilityMeasure (law H):=law_probability H hH.continuous
  have hU : ContDiff ℝ 1 (quadraticCorrection H C):=(contDiff_quadraticCorrection H hH C).of_le (by simp)
  have hF:=law_memLp H f hf.continuous 2
  have hu:=law_memLp H _ hU.continuous 2
  rw [_root_.ProbabilityTheory.covariance_add_left hF hu (hF.add hu),
    _root_.ProbabilityTheory.covariance_add_right hF hF hu,
    _root_.ProbabilityTheory.covariance_add_right hu hF hu,
    _root_.ProbabilityTheory.covariance_comm (quadraticCorrection H C) f,
    quadraticCorrection_covariance H f hH hf C,
    quadraticCorrection_covariance H _ hH hU C]
  ring

lemma hessian_zero_of_diagonal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E→ℝ) (hf : ContDiff ℝ 2 f)
    (hdiag : ∀B : E,fderiv ℝ (fderiv ℝ f) 0 B B=0) : fderiv ℝ (fderiv ℝ f) 0=0 :=by
  ext B C
  have hh:=hdiag (B+C)
  have hs : fderiv ℝ (fderiv ℝ f) 0 C B=fderiv ℝ (fderiv ℝ f) 0 B C :=
    (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq _ _
  simp only [map_add,_root_.add_apply,hdiag,hs,add_zero,zero_add] at hh
  change fderiv ℝ (fderiv ℝ f) 0 B C=0
  linarith

/-! ## General positive-form compensation with local traces

The coefficient is an ordered inverse-form solve. The extra diagonal
trace term has coefficient `2/3`; it comes from differentiating the
coefficient divergence, rather than from the selected Haar contact.
No same-colour vanishing or stationary-action hypothesis is used.
Uniform kinetic/spatial coefficient bounds and positivity for an actual
generated curved law remain separate analytic obligations.
-/
namespace QuadraticTrace
open scoped Matrix

abbrev Coord (ι : Type*) := ι×Fin 3

def localTrace (C : Matrix (Coord ι) (Coord ι) ℝ) (i : ι) : ℝ:=
  ∑k : Fin 3,C (i,k) (i,k)
def localDiagonal (t : ι→ℝ) : Matrix (Coord ι) (Coord ι) ℝ:=
  Matrix.diagonal (fun p=>t p.1)
def initial (K Q : Matrix (Coord ι) (Coord ι) ℝ) : Matrix (Coord ι) (Coord ι) ℝ:=
  -(1/2:ℝ) • (K⁻¹*Q)
/-- The local trace is divided by a positive factor at least one. -/
def traceValue (K Q : Matrix (Coord ι) (Coord ι) ℝ) (δ : ℝ) (i : ι) : ℝ:=
  localTrace (initial K Q) i/(1+δ*localTrace K⁻¹ i)
/-- Preserve the order `K inverse * Q` and the full local-trace counterterm. -/
def corrected (K Q : Matrix (Coord ι) (Coord ι) ℝ) (δ : ℝ) : Matrix (Coord ι) (Coord ι) ℝ:=
  initial K Q-δ • (K⁻¹*localDiagonal (traceValue K Q δ))

omit [Fintype ι] [DecidableEq ι] in
lemma localTrace_sub (A B : Matrix (Coord ι) (Coord ι) ℝ) (i : ι) :
    localTrace (A-B) i=localTrace A i-localTrace B i:=by
  simp [localTrace,sum_sub_distrib]
omit [Fintype ι] [DecidableEq ι] in
lemma localTrace_smul (A : Matrix (Coord ι) (Coord ι) ℝ) (t : ℝ) (i : ι) :
    localTrace (t • A) i=t*localTrace A i:=by
  simp [localTrace,mul_sum]
lemma localTrace_mul_diagonal (A : Matrix (Coord ι) (Coord ι) ℝ) (t : ι→ℝ) (i : ι) :
    localTrace (A*localDiagonal t) i=localTrace A i*t i:=by
  simp [localTrace,localDiagonal,Matrix.mul_diagonal,sum_mul]

lemma one_le_denominator (K : Matrix (Coord ι) (Coord ι) ℝ) (hK : K.PosDef)
    {δ : ℝ} (hδ : 0≤δ) (i : ι) : 1≤1+δ*localTrace K⁻¹ i :=by
  have hd : 0≤localTrace K⁻¹ i:=sum_nonneg (fun k _=>hK.inv.diag_pos.le)
  linarith only [mul_nonneg hδ hd]

lemma denominator_pos (K : Matrix (Coord ι) (Coord ι) ℝ) (hK : K.PosDef)
    {δ : ℝ} (hδ : 0≤δ) (i : ι) : 0<1+δ*localTrace K⁻¹ i :=
  lt_of_lt_of_le zero_lt_one (one_le_denominator K hK hδ i)

/-- The constructed matrix has exactly the trace used in its counterterm. -/
lemma corrected_trace (K Q : Matrix (Coord ι) (Coord ι) ℝ) (hK : K.PosDef)
    {δ : ℝ} (hδ : 0≤δ) (i : ι) :
    localTrace (corrected K Q δ) i=traceValue K Q δ i :=by
  rw [corrected,localTrace_sub,localTrace_smul,localTrace_mul_diagonal]
  unfold traceValue
  field_simp [(denominator_pos K hK hδ i).ne']
  ring

lemma corrected_left (K Q : Matrix (Coord ι) (Coord ι) ℝ) (hK : K.PosDef) (δ : ℝ) :
    K*corrected K Q δ= -(1/2:ℝ) • Q-δ • localDiagonal (traceValue K Q δ) :=by
  have hi : K*K⁻¹=1:=Matrix.mul_nonsing_inv K ((Matrix.isUnit_iff_isUnit_det _).mp hK.isUnit)
  rw [corrected,mul_sub,Matrix.mul_smul,←mul_assoc,hi,one_mul]
  rw [initial,Matrix.mul_smul,←mul_assoc,hi,one_mul]

theorem corrected_equation (K Q : Matrix (Coord ι) (Coord ι) ℝ)
    (hK : K.PosDef) (hQ : Q.IsHermitian) {δ : ℝ} (hδ : 0≤δ) :
    K*corrected K Q δ+(corrected K Q δ)ᴴ*K+
      (2*δ) • localDiagonal (fun i=>localTrace (corrected K Q δ) i)= -Q :=by
  have hl:=corrected_left K Q hK δ
  have hr:=congrArg Matrix.conjTranspose hl
  have hdiag : (localDiagonal (traceValue K Q δ))ᴴ=localDiagonal (traceValue K Q δ):=by
    simp [localDiagonal]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,
    hK.isHermitian.eq,hQ.eq,hdiag,star_trivial] at hr
  rw [hl,hr]
  simp_rw [corrected_trace K Q hK hδ]
  ext a b
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.neg_apply,smul_eq_mul]
  ring

lemma initial_zero_column (K Q : Matrix (Coord ι) (Coord ι) ℝ)
    (T : Finset ι) (hQ : ∀a b,b.1∉T→Q a b=0) (a b : Coord ι) (hb : b.1∉T) :
    initial K Q a b=0 :=by
  simp only [initial,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
  have hz : (∑k : Coord ι,K⁻¹ a k*Q k b)=0:=sum_eq_zero (fun k _=>by rw [hQ k b hb,mul_zero])
  rw [hz,mul_zero]

lemma traceValue_zero_off (K Q : Matrix (Coord ι) (Coord ι) ℝ) (δ : ℝ)
    (T : Finset ι) (hQ : ∀a b,b.1∉T→Q a b=0) (i : ι) (hi : i∉T) :
    traceValue K Q δ i=0 :=by
  unfold traceValue localTrace
  have hz : (∑k : Fin 3,initial K Q (i,k) (i,k))=0:=
    sum_eq_zero (fun k _=>initial_zero_column K Q T hQ _ _ hi)
  rw [hz,zero_div]

/-- A source collar in the input columns is preserved by the same solve. -/
theorem corrected_zero_column (K Q : Matrix (Coord ι) (Coord ι) ℝ) (δ : ℝ)
    (T : Finset ι) (hQ : ∀a b,b.1∉T→Q a b=0) (a b : Coord ι) (hb : b.1∉T) :
    corrected K Q δ a b=0 :=by
  simp only [corrected,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    initial_zero_column K Q T hQ a b hb,localDiagonal,Matrix.mul_diagonal]
  rw [traceValue_zero_off K Q δ T hQ b.1 hb]
  simp


def coordinates : (ι→Vector) ≃ₗ[ℝ] (Coord ι→ℝ):=
  {toFun:=fun B p=>B p.1 p.2
   invFun:=fun x i=>WithLp.toLp 2 (fun k=>x (i,k))
   left_inv:=by intro B;ext i k;rfl
   right_inv:=by intro x;rfl
   map_add':=by intro B C;rfl
   map_smul':=by intro t B;rfl}

def rootBasis : Module.Basis (Coord ι) ℝ (ι→Vector):=Module.Basis.ofEquivFun coordinates

omit [DecidableEq ι] in
lemma coordinates_mass (B : ι→Vector) :
    (∑p : Coord ι,(coordinates B p)^2)=mass B :=by
  change (∑p : Coord ι,(B p.1 p.2)^2)=∑i,‖B i‖^2
  rw [Fintype.sum_prod_type]
  simp_rw [EuclideanSpace.real_norm_sq_eq]


lemma rootBasis_eq (p : Coord ι) : rootBasis p=Pi.single p.1 (EuclideanSpace.basisFun (Fin 3) ℝ p.2) :=by
  apply coordinates.injective
  funext q
  have hrepr : coordinates (rootBasis p) q=if q=p then (1:ℝ) else 0:=by
    change (rootBasis.repr (rootBasis p)) q=_
    simp [Finsupp.single_apply,eq_comm]
  rw [hrepr]
  change (if q=p then (1:ℝ) else 0)=((Pi.single p.1 (EuclideanSpace.basisFun (Fin 3) ℝ p.2) : ι→Vector) q.1) q.2
  simp only [Pi.single_apply,EuclideanSpace.basisFun_apply]
  by_cases h1 : q.1=p.1 <;> by_cases h2 : q.2=p.2
  · have hp : q=p:=Prod.ext h1 h2
    simp [hp]
  · have hp : q≠p:=fun h=>h2 (congrArg Prod.snd h)
    simp [h1,h2,hp]
  · have hp : q≠p:=fun h=>h1 (congrArg Prod.fst h)
    simp [h1,hp]
  · have hp : q≠p:=fun h=>h1 (congrArg Prod.fst h)
    simp [h1,hp]

def bilinearForm (K : (ι→Vector)→L[ℝ] (ι→Vector)→L[ℝ] ℝ) :
    LinearMap.BilinForm ℝ (ι→Vector):=
  {toFun:=fun B=>(K B).toLinearMap
   map_add':=by intro B C;ext D;simp
   map_smul':=by intro t B;ext D;simp}

def formMatrix (K : (ι→Vector)→L[ℝ] (ι→Vector)→L[ℝ] ℝ) :
    Matrix (Coord ι) (Coord ι) ℝ:=(bilinearForm K).toMatrix rootBasis

lemma formMatrix_pair (K : (ι→Vector)→L[ℝ] (ι→Vector)→L[ℝ] ℝ) (B C : ι→Vector) :
    K B C=coordinates B ⬝ᵥ (formMatrix K)*ᵥ coordinates C :=by
  have hh:=(bilinearForm K).apply_eq_dotProduct_toMatrix_mulVec rootBasis B C
  exact hh

lemma formMatrix_pos (K : (ι→Vector)→L[ℝ] (ι→Vector)→L[ℝ] ℝ)
    (hK : ∀B C,K B C=K C B) (hpos : ∀B : ι→Vector,B≠0→0<K B B) :
    (formMatrix K).PosDef :=by
  have hs : (bilinearForm K).IsSymm:=⟨hK⟩
  apply ((bilinearForm K).posDef_toQuadraticMap_iff_matrix rootBasis hs).mp
  exact hpos

def matrixField (C : Matrix (Coord ι) (Coord ι) ℝ) : (ι→Vector)→L[ℝ] (ι→Vector):=
  LinearMap.toContinuousLinearMap (coordinates.symm.toLinearMap.comp
    ((Matrix.toLin' C).comp coordinates.toLinearMap))

lemma coordinates_matrixField (C : Matrix (Coord ι) (Coord ι) ℝ) (B : ι→Vector) :
    coordinates (matrixField C B)=C*ᵥ coordinates B :=by
  change coordinates (coordinates.symm (C*ᵥ coordinates B))=_
  exact coordinates.apply_symm_apply _

lemma formMatrix_matrixField (K : (ι→Vector)→L[ℝ] (ι→Vector)→L[ℝ] ℝ)
    (C : Matrix (Coord ι) (Coord ι) ℝ) (B : ι→Vector) :
    K B (matrixField C B)=coordinates B ⬝ᵥ (formMatrix K*C)*ᵥ coordinates B :=by
  rw [formMatrix_pair,coordinates_matrixField,Matrix.mulVec_mulVec]

lemma localDiagonal_quadratic (t : ι→ℝ) (B : ι→Vector) :
    coordinates B ⬝ᵥ (localDiagonal t)*ᵥ coordinates B=
      ∑i : ι,t i*‖B i‖^2 :=by
  change (∑p : Coord ι,B p.1 p.2*((Matrix.diagonal (fun q : Coord ι=>t q.1))*ᵥ coordinates B) p)=_
  simp only [Matrix.mulVec_diagonal,Fintype.sum_prod_type]
  change (∑i : ι,∑k : Fin 3,B i k*(t i*B i k))=_
  apply sum_congr rfl
  intro i _
  rw [EuclideanSpace.real_norm_sq_eq]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  ring

theorem corrected_field_balance (K Q : (ι→Vector)→L[ℝ] (ι→Vector)→L[ℝ] ℝ)
    (hK : ∀B C,K B C=K C B) (hpos : ∀B : ι→Vector,B≠0→0<K B B)
    (B : ι→Vector) :
    2*K B (matrixField (corrected (formMatrix K) (formMatrix Q) (1/3)) B)+
      (2/3:ℝ)*(∑i : ι,localTrace (corrected (formMatrix K) (formMatrix Q) (1/3)) i*‖B i‖^2)=
        -Q B B :=by
  have hp:=formMatrix_pos K hK hpos
  have hl:=corrected_left (formMatrix K) (formMatrix Q) hp (1/3)
  rw [formMatrix_matrixField,hl]
  simp only [Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,
    dotProduct_smul,smul_eq_mul]
  rw [←formMatrix_pair,localDiagonal_quadratic]
  simp_rw [corrected_trace (formMatrix K) (formMatrix Q) hp (by norm_num : (0:ℝ)≤1/3)]
  ring


def fieldCoefficient (C : Matrix (Coord ι) (Coord ι) ℝ) (p : Coord ι) : (ι→Vector)→L[ℝ] ℝ:=
  (ContinuousLinearMap.proj p).comp
    ((LinearMap.toContinuousLinearMap coordinates.toLinearMap).comp (matrixField C))

lemma fieldCoefficient_apply (C : Matrix (Coord ι) (Coord ι) ℝ) (p : Coord ι) (B : ι→Vector) :
    fieldCoefficient C p B=matrixField C B p.1 p.2:=rfl

lemma fieldCoefficient_basis (C : Matrix (Coord ι) (Coord ι) ℝ) (p q : Coord ι) :
    fieldCoefficient C p (rootBasis q)=C p q :=by
  change coordinates (matrixField C (rootBasis q)) p=_
  rw [coordinates_matrixField]
  have he : coordinates (rootBasis q)=Pi.single q 1:=by
    funext a
    change rootBasis.repr (rootBasis q) a=_
    simp [Finsupp.single_apply,Pi.single_apply,eq_comm]
  rw [he,Matrix.mulVec_single_one]
  rfl

lemma sum_fieldCoefficient (C : Matrix (Coord ι) (Coord ι) ℝ) (B : ι→Vector) :
    (∑p : Coord ι,fieldCoefficient C p B • rootBasis p)=matrixField C B :=
  rootBasis.sum_repr (matrixField C B)

lemma massPairL_root (B : ι→Vector) (p : Coord ι) :
    massPairL B (rootBasis p)=⟪B p.1,EuclideanSpace.basisFun (Fin 3) ℝ p.2⟫_ℝ :=by
  rw [massPairL_apply,rootBasis_eq,sum_eq_single p.1]
  · simp
  · intro i _ hi;simp [Pi.single_eq_of_ne hi]
  · simp

def matrixCorrection (H : (ι→Vector)→ℝ) (C : Matrix (Coord ι) (Coord ι) ℝ) (B : ι→Vector) : ℝ:=
  ∑p : Coord ι,scoreCorrection H (fieldCoefficient C p) p.1
    (EuclideanSpace.basisFun (Fin 3) ℝ p.2) B


def matrixFamily (C : Matrix (Coord ι) (Coord ι) ℝ) (k : Fin 3) :
    (ι→Vector)→L[ℝ] (ι→ℝ):=
  ContinuousLinearMap.pi (fun i=>fieldCoefficient C (i,k))

lemma matrixCorrection_eq_quadraticCorrection (H : (ι→Vector)→ℝ)
    (C : Matrix (Coord ι) (Coord ι) ℝ) :
    matrixCorrection H C=quadraticCorrection H (matrixFamily C) :=by
  funext B
  unfold matrixCorrection quadraticCorrection
  rw [Fintype.sum_prod_type,sum_comm]
  rfl

lemma matrixCorrection_mean_zero (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (C : Matrix (Coord ι) (Coord ι) ℝ) :
    (∫B,matrixCorrection H C B ∂law H)=0 :=by
  rw [matrixCorrection_eq_quadraticCorrection]
  exact quadraticCorrection_mean_zero H hH (matrixFamily C)

lemma contDiff_linear_scoreCorrection (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (L : (ι→Vector)→L[ℝ] ℝ) (i : ι) (u : Vector) :
    ContDiff ℝ ω (scoreCorrection H L i u):=
  contDiff_scoreCorrection_all H L hH L.contDiff i u

lemma contDiff_matrixCorrection (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (C : Matrix (Coord ι) (Coord ι) ℝ) : ContDiff ℝ ω (matrixCorrection H C):=
  ContDiff.sum (fun p _=>contDiff_linear_scoreCorrection H hH (fieldCoefficient C p) _ _)


theorem matrixCorrection_jets (H : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (C : Matrix (Coord ι) (Coord ι) ℝ) (B : ι→Vector) :
    matrixCorrection H C 0= -(∑i : ι,localTrace C i) ∧
      fderiv ℝ (matrixCorrection H C) 0 B=fderiv ℝ H 0 (matrixField C B) ∧
      fderiv ℝ (fderiv ℝ (matrixCorrection H C)) 0 B B=
        2*regularizedForm H B (matrixField C B)+
          (2/3:ℝ)*(∑i : ι,localTrace C i*‖B i‖^2) :=by
  have hj (p : Coord ι):=linear_scoreCorrection_full_jets H hH (fieldCoefficient C p) p.1
    (EuclideanSpace.basisFun (Fin 3) ℝ p.2) B
  have hd (p : Coord ι) : ContDiff ℝ 2 (scoreCorrection H (fieldCoefficient C p) p.1
      (EuclideanSpace.basisFun (Fin 3) ℝ p.2)):=
    (contDiff_linear_scoreCorrection H hH _ _ _).of_le (by simp)
  refine ⟨?_,?_,?_⟩
  · unfold matrixCorrection
    simp only [(hj _).1,←rootBasis_eq,fieldCoefficient_basis,sum_neg_distrib,
      localTrace,Fintype.sum_prod_type]
  · unfold matrixCorrection
    rw [fderiv_fun_sum (fun p _=>(hd p).differentiable (by norm_num) 0)]
    simp only [_root_.sum_apply,(hj _).2.1]
    rw [←sum_fieldCoefficient C B,map_sum]
    simp only [map_smul,smul_eq_mul,rootBasis_eq]
  · unfold matrixCorrection
    rw [hessian_sum _ hd]
    simp_rw [(hj _).2.2,←rootBasis_eq,fieldCoefficient_basis]
    have hk (p : Coord ι) :
        fderiv ℝ (fderiv ℝ H) 0 B (rootBasis p)+
          (4/3:ℝ)*⟪B p.1,EuclideanSpace.basisFun (Fin 3) ℝ p.2⟫_ℝ=
        regularizedForm H B (rootBasis p) :=by
      simp only [regularizedForm,_root_.add_apply,_root_.smul_apply,smul_eq_mul,massPairL_root]
    simp_rw [hk]
    rw [sum_add_distrib]
    have hfirst : (∑p : Coord ι,2*fieldCoefficient C p B*regularizedForm H B (rootBasis p))=
        2*regularizedForm H B (matrixField C B) :=by
      rw [←sum_fieldCoefficient C B,map_sum]
      simp only [map_smul,smul_eq_mul]
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      ring
    rw [hfirst]
    congr 1
    simp only [Fintype.sum_prod_type,localTrace]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [sum_mul,mul_sum]
    apply sum_congr rfl
    intro k _
    ring


/-- Explicit coefficients for the actual Haar quadratic correction. -/
def normalFormMatrix (H f : (ι→Vector)→ℝ) : Matrix (Coord ι) (Coord ι) ℝ:=
  corrected (formMatrix (regularizedForm H)) (formMatrix (fderiv ℝ (fderiv ℝ f) 0)) (1/3)

/-- Complete quadratic cancellation with both lower jets and the Haar mean retained.
The positive-form hypothesis and every quantitative coefficient bound remain explicit. -/
theorem full_normalForm (H f : (ι→Vector)→ℝ) (hH : ContDiff ℝ ω H)
    (hf : ContDiff ℝ 2 f)
    (hpos : ∀B : ι→Vector,B≠0→0<regularizedForm H B B) :
    matrixCorrection H (normalFormMatrix H f) 0=
        -(∑i : ι,localTrace (normalFormMatrix H f) i) ∧
      (∀B : ι→Vector,fderiv ℝ (matrixCorrection H (normalFormMatrix H f)) 0 B=
        fderiv ℝ H 0 (matrixField (normalFormMatrix H f) B)) ∧
      fderiv ℝ (fderiv ℝ (f+matrixCorrection H (normalFormMatrix H f))) 0=0 ∧
      (∫B,matrixCorrection H (normalFormMatrix H f) B ∂law H)=0 :=by
  let C:=normalFormMatrix H f
  have hj (B : ι→Vector):=matrixCorrection_jets H hH C B
  refine ⟨(hj 0).1,fun B=>(hj B).2.1,?_,matrixCorrection_mean_zero H hH C⟩
  apply hessian_zero_of_diagonal _ (hf.add ((contDiff_matrixCorrection H hH C).of_le (by simp)))
  intro B
  rw [hessian_add _ _ hf ((contDiff_matrixCorrection H hH C).of_le (by simp)),(hj B).2.2]
  have hh:=corrected_field_balance (regularizedForm H) (fderiv ℝ (fderiv ℝ f) 0)
    (regularizedForm_symm H (hH.of_le (by simp))) hpos B
  change 2*regularizedForm H B (matrixField C B)+
      (2/3:ℝ)*(∑i : ι,localTrace C i*‖B i‖^2)=
        -fderiv ℝ (fderiv ℝ f) 0 B B at hh
  linarith only [hh]


end QuadraticTrace

end LinearCorrection

section ActualSmooth
open StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAveragedClassical SU2WilsonAveragedBlock SU2WilsonAveragedRooted
open SU2WilsonAveragedRootedHistory SU2WilsonAveragedLaplace SU2WilsonAveragedHaarHistory
open SU2WilsonAveragedFixedRoot SU2WilsonAveragedPressure
open SU2WilsonAveragedKernel SU2WilsonAveragedSmallFieldHessian WilsonFlatKineticComparison
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma contDiff_relativeKernelCost_all (s : ℝ) (q : X→ℍ) (v : X→SU2)
    (hq : ContDiff ℝ ω q) (hv : ContDiff ℝ ω (fun x=>quaternion (v x))) :
    ContDiff ℝ ω (fun x=>relativeKernelCost s (q x) (v x)) := by
  have he : (fun x=>relativeKernelCost s (q x) (v x))=
      (fun x=>-(s*⟪quaternion (v x),q x⟫_ℝ)+Real.log (Z s (q x))+Real.log (rho s 1 1)) := by
    funext x
    change -Real.log (rho s (q x) (v x))+Real.log (rho s 1 1)=_
    rw [rho,Real.log_div (weight_pos s (q x) (v x)).ne' (Z_pos s (q x)).ne']
    simp only [SU2WilsonAveragedKernel.weight,ContinuousMap.coe_mk,Real.log_exp,pairing]
    ring
  rw [he]
  exact ((contDiff_const.mul (hv.inner ℝ hq)).neg.add
    (((contDiff_Z s).comp hq).log (fun x=>(Z_pos s (q x)).ne'))).add contDiff_const

lemma contDiff_jointCost_reference_all {n : ℕ} (β α : ℝ)
    (V R : X→Field n) (u : X→RootConfig n)
    (hV : ∀e,ContDiff ℝ ω (fun x=>quaternion (V x e)))
    (hR : ∀e,ContDiff ℝ ω (fun x=>quaternion (R x e)))
    (hu : ∀i,ContDiff ℝ ω (fun x=>quaternion (u x i))) :
    ContDiff ℝ ω (fun x=>jointCost β α (V x) (rootedSection n (R x) (u x))) := by
  apply ContDiff.add
  · exact contDiff_const.mul (contDiff_action_components _ (contDiff_quaternion_section R u hR hu))
  · apply ContDiff.sum
    intro l _
    exact contDiff_relativeKernelCost_all (α*β) _ _
      (contDiff_mean_section R u hR hu l) (hV l)

lemma contDiff_fixedReferenceCost_all (n : ℕ) (β α : ℝ) (R : Field n) : ∀j
    (V : X→Field n) (u : X→NoiseConfig n j)
    (_hV : ∀e,ContDiff ℝ ω (fun x=>quaternion (V x e)))
    (_hu : ∀i,ContDiff ℝ ω (fun x=>quaternion (u x i))),
    ContDiff ℝ ω (fun x=>historyCost n j β α (V x,fixedRootMap n j R (u x))) := by
  intro j
  induction j with
  | zero=>
    intro V u hV hu
    simpa only [historyCost_zero,fixedRootMap] using
      contDiff_jointCost_reference_all β α V (fun _=>R) u hV (fun _=>contDiff_const) hu
  | succ j ih=>
    intro V u hV hu
    let P (x : X):=finestField n j (fixedRootMap n j R (fun i=>u x (.inl i)))
    let w (x : X) (i : RootIndex (scaleIndex n (j+1))):=u x (.inr i)
    have hP : ∀e,ContDiff ℝ ω (fun x=>quaternion (P x e)) :=
      contDiff_finest_fixedReference n R j (fun x i=>u x (.inl i)) (fun i=>hu (.inl i))
    have hp:=ih V (fun x i=>u x (.inl i)) hV (fun i=>hu (.inl i))
    have hj:=contDiff_jointCost_reference_all β α P (fun _=>referenceFamily n R (j+1)) w hP
      (fun _=>contDiff_const) (fun i=>hu (.inr i))
    have hbare : ContDiff ℝ ω (fun x=>β*SU2WilsonAssembly.ScaleTwo.totalAction _ (P x)) :=
      contDiff_const.mul (contDiff_action_components P hP)
    convert! (hj.add hp).sub hbare using 1
    funext x
    exact historyCost_succ n j β α (V x) _

lemma contDiff_translatedCost_all (n j : ℕ) (β α : ℝ) (V : Field n)
    (A : WilsonHaarSchurResponse.CoarseTangent n) (m : HistoryTangent n j) :
    ContDiff ℝ ω (WilsonHaarSchurResponse.cost n j β α V A m) := by
  apply contDiff_fixedReferenceCost_all n β α V j
  · intro e
    simpa only [WilsonHaarSchurResponse.coarseRay,WilsonFlatKineticComparison.leftVariation,
      quaternion_mul,vectorL_imaginary,Function.comp_def] using
      ((contDiff_quaternion_expChart.comp (by fun_prop : ContDiff ℝ ω
        (fun p : ℝ × HistoryTangent n j=>p.1 • A e))).mul contDiff_const)
  intro i
  simpa only [WilsonHaarSchurResponse.shift,Pi.mul_apply,quaternion_mul,Function.comp_def] using
    ((contDiff_quaternion_expChart.comp (by fun_prop : ContDiff ℝ ω
      (fun p : ℝ × HistoryTangent n j=>p.1 • m i))).mul
      (contDiff_quaternion_expChart.comp (by fun_prop : ContDiff ℝ ω
        (fun p : ℝ × HistoryTangent n j=>p.2 i))))

lemma contDiff_score_all (n j : ℕ) (β α : ℝ) (V : Field n)
    (A : WilsonHaarSchurResponse.CoarseTangent n) (m : HistoryTangent n j) :
    ContDiff ℝ ω (WilsonHaarSchurResponse.score n j β α V A m) := by
  unfold WilsonHaarSchurResponse.score
  exact (((contDiff_translatedCost_all n j β α V A m).fderiv_right (by simp)).comp
    (by fun_prop : ContDiff ℝ ω (fun b : HistoryTangent n j=>((0:ℝ),b)))).clm_apply contDiff_const

lemma contDiff_fixedChartCost (n j : ℕ) (β α : ℝ) (V : Field n) :
    ContDiff ℝ ω (fixedChartCost n j β α V) := by
  have hh := (contDiff_translatedCost_all n j β α V (0 : WilsonHaarSchurResponse.CoarseTangent n)
    (0 : HistoryTangent n j)).comp
    (by fun_prop : ContDiff ℝ ω (fun b : HistoryTangent n j=>((0:ℝ),b)))
  change ContDiff ℝ ω (fun b=>historyCost n j β α (V,fixedChart n j V b))
  simpa only [Function.comp_def,WilsonHaarSchurResponse.cost_zero] using hh

lemma law_fixedChartCost (n j : ℕ) (β α : ℝ) (V : Field n) :
    law (fixedChartCost n j β α V)=WilsonHaarSchurResponse.law n j β α V := rfl

open WilsonCycleResponse WilsonFlatKineticComparison

lemma normalizedHistory_conjugate (n j : ℕ) (β α : ℝ) (g : SU2) (V : Field n)
    (u : NoiseConfig n j) :
    historyCost n j β α ((fun e=>g*V e*g⁻¹),fixedRootMap n j 1 (fun i=>g*u i*g⁻¹))=
      historyCost n j β α (V,fixedRootMap n j 1 u) :=by
  have h:=SU2WilsonAveragedRegionalResponse.Conjugation.historyCost_conjugate n j β α g⁻¹
    (fun e=>g*V e*g⁻¹) u
  simp only [inv_inv] at h
  have he : WilsonDyadicGeometry.gaugeAct (fun _ : Site 4 n=>g⁻¹) (fun e=>g*V e*g⁻¹)=V :=by
    funext e
    simp [WilsonDyadicGeometry.gaugeAct,mul_assoc]
  rwa [he] at h

lemma cost_halfTurn (n j : ℕ) (β α : ℝ) (A : WilsonHaarSchurResponse.CoarseTangent n)
    (m B : HistoryTangent n j) (i : Fin 3) (t : ℝ) :
    WilsonHaarSchurResponse.cost n j β α 1 (piHalfTurn i A) (piHalfTurn i m) (t,piHalfTurn i B)=
      WilsonHaarSchurResponse.cost n j β α 1 A m (t,B) :=by
  let g:=axisGroup i
  have hr (r : ℝ) (a : Vector) : expChart (r • halfTurn i a)=g*expChart (r • a)*g⁻¹ :=by
    rw [←map_smul,expChart_halfTurn]
  have hV : WilsonHaarSchurResponse.coarseRay n 1 (piHalfTurn i A) t=
      fun e=>g*WilsonHaarSchurResponse.coarseRay n 1 A t e*g⁻¹ :=by
    funext e
    simp only [WilsonHaarSchurResponse.coarseRay,leftVariation,vectorL_imaginary,
      Pi.one_apply,mul_one,piHalfTurn_apply,hr]
  have hu : WilsonHaarSchurResponse.shift n j (piHalfTurn i m) t*
      (fun k=>expChart (piHalfTurn i B k))=
      fun k=>g*(WilsonHaarSchurResponse.shift n j m t*(fun k=>expChart (B k))) k*g⁻¹ :=by
    funext k
    simp only [WilsonHaarSchurResponse.shift,Pi.mul_apply,piHalfTurn_apply,hr,expChart_halfTurn]
    dsimp only [g]
    group
  unfold WilsonHaarSchurResponse.cost
  rw [hV,hu]
  exact normalizedHistory_conjugate n j β α g _ _

lemma score_halfTurn (n j : ℕ) (β α : ℝ) (A : WilsonHaarSchurResponse.CoarseTangent n)
    (m B : HistoryTangent n j) (i : Fin 3) :
    WilsonHaarSchurResponse.score n j β α 1 (piHalfTurn i A) (piHalfTurn i m) (piHalfTurn i B)=
      WilsonHaarSchurResponse.score n j β α 1 A m B :=by
  have h1:=deriv_ray ((contDiff_translatedCost_all n j β α 1 (piHalfTurn i A)
    (piHalfTurn i m)).differentiable (by simp))
    ((0:ℝ),piHalfTurn i B) ((1:ℝ),(0:HistoryTangent n j)) 0
  have h2:=deriv_ray ((contDiff_translatedCost_all n j β α 1 A m).differentiable (by simp))
    ((0:ℝ),B) ((1:ℝ),(0:HistoryTangent n j)) 0
  have hd1 : deriv (fun t : ℝ=>WilsonHaarSchurResponse.cost n j β α 1
      (piHalfTurn i A) (piHalfTurn i m) (t,piHalfTurn i B)) 0=
      WilsonHaarSchurResponse.score n j β α 1 (piHalfTurn i A) (piHalfTurn i m) (piHalfTurn i B) :=by
    simpa [WilsonHaarSchurResponse.score] using h1
  have hd2 : deriv (fun t : ℝ=>WilsonHaarSchurResponse.cost n j β α 1 A m (t,B)) 0=
      WilsonHaarSchurResponse.score n j β α 1 A m B :=by
    simpa [WilsonHaarSchurResponse.score] using h2
  have he : (fun t : ℝ=>WilsonHaarSchurResponse.cost n j β α 1
      (piHalfTurn i A) (piHalfTurn i m) (t,piHalfTurn i B))=
      fun t=>WilsonHaarSchurResponse.cost n j β α 1 A m (t,B) :=funext (cost_halfTurn n j β α A m B i)
  rw [he,hd2] at hd1
  exact hd1.symm

lemma cost_neg_directions (n j : ℕ) (β α : ℝ) (V : Field n)
    (A : WilsonHaarSchurResponse.CoarseTangent n) (m B : HistoryTangent n j) (t : ℝ) :
    WilsonHaarSchurResponse.cost n j β α V (-A) (-m) (t,B)=
      WilsonHaarSchurResponse.cost n j β α V A m (-t,B) :=by
  have hV : WilsonHaarSchurResponse.coarseRay n V (-A) t=
      WilsonHaarSchurResponse.coarseRay n V A (-t) :=by
    funext e
    change expChart (t • vectorL (imaginary ((-A) e)))*V e=
      expChart ((-t) • vectorL (imaginary (A e)))*V e
    simp only [Pi.neg_apply,vectorL_imaginary,smul_neg,neg_smul]
  have hm : WilsonHaarSchurResponse.shift n j (-m) t=WilsonHaarSchurResponse.shift n j m (-t) :=by
    funext i
    change expChart (t • ((-m) i))=expChart ((-t) • m i)
    simp only [Pi.neg_apply,smul_neg,neg_smul]
  unfold WilsonHaarSchurResponse.cost
  rw [hV,hm]

lemma score_neg_directions (n j : ℕ) (β α : ℝ) (V : Field n)
    (A : WilsonHaarSchurResponse.CoarseTangent n) (m B : HistoryTangent n j) :
    WilsonHaarSchurResponse.score n j β α V (-A) (-m) B=
      -WilsonHaarSchurResponse.score n j β α V A m B :=by
  let f : ℝ→ℝ:=fun t=>WilsonHaarSchurResponse.cost n j β α V A m (t,B)
  let g : ℝ→ℝ:=fun t=>WilsonHaarSchurResponse.cost n j β α V (-A) (-m) (t,B)
  have hf : ContDiff ℝ 1 f :=(contDiff_translatedCost_all n j β α V A m).comp
    (by fun_prop : ContDiff ℝ ω (fun t : ℝ=>(t,B))) |>.of_le (by simp)
  have hd :=(hf.differentiable (by norm_num) (- (0:ℝ))).hasDerivAt.comp 0 (hasDerivAt_id (0:ℝ)).neg
  have he : (fun t : ℝ=>f (-t))=g:=funext (fun t=>(cost_neg_directions n j β α V A m B t).symm)
  change HasDerivAt (fun t=>f (-t)) (deriv f (-0)*(-1)) 0 at hd
  rw [he] at hd
  have he1 : deriv f 0=WilsonHaarSchurResponse.score n j β α V A m B :=by
    simpa [f,WilsonHaarSchurResponse.score] using deriv_ray
      ((contDiff_translatedCost_all n j β α V A m).differentiable (by simp))
      ((0:ℝ),B) ((1:ℝ),(0:HistoryTangent n j)) 0
  have he2 : deriv g 0=WilsonHaarSchurResponse.score n j β α V (-A) (-m) B :=by
    simpa [g,WilsonHaarSchurResponse.score] using deriv_ray
      ((contDiff_translatedCost_all n j β α V (-A) (-m)).differentiable (by simp))
      ((0:ℝ),B) ((1:ℝ),(0:HistoryTangent n j)) 0
  simpa only [neg_zero,he1,he2,mul_neg_one] using hd.deriv

lemma score_axis_odd (n j : ℕ) (β α : ℝ) (i k : Fin 3)
    (a : Link 4 n→ℝ) (m b : NoiseIndex n j→ℝ) :
    WilsonHaarSchurResponse.score n j β α 1 (axisField i a) (axisField i m) (axisField k (-b))=
      -WilsonHaarSchurResponse.score n j β α 1 (axisField i a) (axisField i m) (axisField k b) :=by
  by_cases hik:i=k
  · subst k
    obtain ⟨r,hr⟩:=exists_ne i
    have h:=score_halfTurn n j β α (axisField i a) (axisField i m) (axisField i b) r
    rw [axisField_halfTurn,axisField_halfTurn,axisField_halfTurn] at h
    have hs : axisSign r i= -1:=by simp [axisSign,hr.symm]
    rw [hs,neg_one_smul,neg_one_smul,neg_one_smul,score_neg_directions] at h
    rw [axisField_neg]
    linarith
  · have hz (c : NoiseIndex n j→ℝ) :
        WilsonHaarSchurResponse.score n j β α 1 (axisField i a) (axisField i m) (axisField k c)=0 :=by
      have h:=score_halfTurn n j β α (axisField i a) (axisField i m) (axisField k c) k
      rw [axisField_halfTurn,axisField_halfTurn,axisField_halfTurn] at h
      have hs : axisSign k i= -1:=by simp [axisSign,hik]
      have hk : axisSign k k=1:=by simp [axisSign]
      rw [hs,hk,neg_one_smul,neg_one_smul,one_smul,score_neg_directions] at h
      linarith
    rw [hz,hz,neg_zero]

lemma score_axis_hessian_zero (n j : ℕ) (β α : ℝ) (i k : Fin 3)
    (a : Link 4 n→ℝ) (m b c : NoiseIndex n j→ℝ) :
    fderiv ℝ (fderiv ℝ (WilsonHaarSchurResponse.score n j β α 1 (axisField i a) (axisField i m)))
      0 (axisField k b) (axisField k c)=0 :=by
  let L : (NoiseIndex n j→ℝ)→L[ℝ] HistoryTangent n j:=LinearMap.toContinuousLinearMap
    {toFun:=axisField k
     map_add':=by intro x y;funext l;simp [axisField,add_smul]
     map_smul':=by intro t x;funext l;simp [axisField,smul_smul]}
  have hf : ContDiff ℝ 2 (WilsonHaarSchurResponse.score n j β α 1 (axisField i a) (axisField i m)):=
    (contDiff_score_all n j β α 1 (axisField i a) (axisField i m)).of_le (by simp)
  have h:=odd_hessian_zero _ (hf.comp L.contDiff)
    (score_axis_odd n j β α i k a m) b c
  change fderiv ℝ (fderiv ℝ (fun x=>WilsonHaarSchurResponse.score n j β α 1 (axisField i a) (axisField i m) (L x))) 0 b c=0 at h
  rw [hessian_comp_linear_apply _ hf L] at h
  simp only [map_zero] at h
  convert! h using 1

lemma fixedChartCost_first_zero {α β : ℝ} (hα : 0≤α) (hβ : 0≤β)
    (n j : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0) :
    fderiv ℝ (fixedChartCost n j β α V) 0=0 :=by
  have hzero : fixedChartCost n j β α V 0=0 :=by
    have h:=WilsonHaarSchurResponse.cost_at_zero_noise n j β α V
      (0 : WilsonHaarSchurResponse.CoarseTangent n) (0 : HistoryTangent n j) 0
    rw [WilsonHaarSchurResponse.cost_zero,
      WilsonHaarSchurResponse.normalizerRay_zero n j (mul_nonneg hα hβ) V hV] at h
    simpa only [WilsonHaarSchurResponse.classicalRay,WilsonHaarSchurResponse.coarseRay,
      WilsonFlatKineticComparison.leftVariation_zero,fixedRay,zero_smul,fixedChart_zero,
      historyAction_one,hV,mul_zero,add_zero,fixedChartCost] using h
  have hm : IsLocalMin (fixedChartCost n j β α V) 0 :=by
    filter_upwards [] with B
    rw [hzero]
    exact historyCost_nonneg n j hβ hα _
  exact hm.fderiv_eq_zero

lemma fixedChartCost_hessian_lower {α β : ℝ} (hα : 0≤α) (hβ : 0≤β)
    (n j : ℕ) (V : Field n) (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V=0)
    (B : HistoryTangent n j) :
    β*‖WilsonFlatKineticElimination.noiseRows n j α V B‖^2≤
      fderiv ℝ (fderiv ℝ (fixedChartCost n j β α V)) 0 B B :=by
  have he : (fun t : ℝ=>fixedChartCost n j β α V (t • B))=
      fun t=>WilsonHaarSchurResponse.cost n j β α V (0 : WilsonHaarSchurResponse.CoarseTangent n) B (t,0) :=by
    funext t
    change historyCost n j β α (V,fixedRootMap n j V (fun i=>expChart (t • B i)))=
      historyCost n j β α (WilsonHaarSchurResponse.coarseRay n V 0 t,
        fixedRootMap n j V (WilsonHaarSchurResponse.shift n j B t*(fun i=>expChart ((0:HistoryTangent n j) i))))
    have hV0 : WilsonHaarSchurResponse.coarseRay n V 0 t=V :=by
      funext e
      change expChart (t • vectorL (imaginary (0 : Vector)))*V e=V e
      simp
    have hu : WilsonHaarSchurResponse.shift n j B t*(fun i=>expChart ((0:HistoryTangent n j) i))=
        fun i=>expChart (t • B i) :=by
      funext i
      change expChart (t • B i)*expChart (0 : Vector)=expChart (t • B i)
      rw [expChart_zero,mul_one]
    rw [hV0,hu]
  have hd1 : deriv (deriv (fun t : ℝ=>fixedChartCost n j β α V (t • B))) 0=
      fderiv ℝ (fderiv ℝ (fixedChartCost n j β α V)) 0 B B :=by
    simpa only [zero_add,zero_smul] using deriv2_ray ((contDiff_fixedChartCost n j β α V).of_le (by simp)) 0 B 0
  have hd2 : deriv (deriv (fun t : ℝ=>WilsonHaarSchurResponse.cost n j β α V
      (0 : WilsonHaarSchurResponse.CoarseTangent n) B (t,0))) 0=
      WilsonHaarSchurResponse.contact n j β α V 0 B 0 :=by
    simpa [WilsonHaarSchurResponse.contact] using deriv2_ray
      (WilsonHaarSchurResponse.contDiff_cost n j β α V 0 B)
      ((0:ℝ),(0 : HistoryTangent n j)) ((1:ℝ),(0 : HistoryTangent n j)) 0
  have hh:=congrArg (fun f : ℝ→ℝ=>deriv (deriv f) 0) he
  rw [hd1,hd2,WilsonHaarSchurResponse.contact_zero_decomposition hα n j β V hV] at hh
  have hn:=WilsonHaarSchurResponse.normalizerRay_second_nonneg n j (mul_nonneg hα hβ) V hV B
  have hr:=WilsonFlatKineticElimination.rowL_split n j α V (0 : WilsonHaarSchurResponse.CoarseTangent n) B
  simp only [map_zero,add_zero] at hr
  rw [hr] at hh
  linarith

lemma fixedChartCost_halfTurn (n j : ℕ) (β α : ℝ) (i : Fin 3) (B : HistoryTangent n j) :
    fixedChartCost n j β α 1 (piHalfTurn i B)=fixedChartCost n j β α 1 B :=by
  have h:=WilsonCurrentWard.groupCost_conjugate n j β α (axisGroup i) (fun k=>expChart (B k))
  simp only [WilsonCurrentWard.freeHistory_one_eq_fixedRootMap] at h
  change historyCost n j β α (1,fixedRootMap n j 1 (fun k=>expChart (piHalfTurn i B k)))=
    historyCost n j β α (1,fixedRootMap n j 1 (fun k=>expChart (B k)))
  simp only [piHalfTurn_apply,expChart_halfTurn]
  exact h

abbrev JointIndex (n j : ℕ):=Link 4 n⊕NoiseIndex n j

def jointTranslatedCost (n j : ℕ) (β α : ℝ) (B : HistoryTangent n j)
    (w : JointIndex n j→Vector) : ℝ :=
  historyCost n j β α ((fun l=>expChart (w (.inl l))),
    fixedRootMap n j 1 (fun i=>expChart (w (.inr i))*expChart (B i)))

lemma contDiff_jointTranslatedCost (n j : ℕ) (β α : ℝ) (B : HistoryTangent n j) :
    ContDiff ℝ ω (jointTranslatedCost n j β α B) :=by
  apply contDiff_fixedReferenceCost_all n β α 1 j
  · intro l
    exact contDiff_quaternion_expChart.comp (by fun_prop)
  intro i
  simp only [quaternion_mul]
  exact (contDiff_quaternion_expChart.comp (by fun_prop)).mul contDiff_const

lemma jointTranslatedCost_ray (n j : ℕ) (β α : ℝ) (B m : HistoryTangent n j)
    (A : WilsonHaarSchurResponse.CoarseTangent n) (t : ℝ) :
    jointTranslatedCost n j β α B (t • Sum.elim A m)=
      WilsonHaarSchurResponse.cost n j β α 1 A m (t,B) :=by
  have he : (fun l=>expChart ((t • Sum.elim A m) (.inl l)))=
      WilsonHaarSchurResponse.coarseRay n 1 A t :=by
    funext l
    change expChart (t • A l)=expChart (t • vectorL (imaginary (A l)))*1
    rw [vectorL_imaginary,mul_one]
  have hu : (fun i=>expChart ((t • Sum.elim A m) (.inr i))*expChart (B i))=
      WilsonHaarSchurResponse.shift n j m t*(fun i=>expChart (B i)) :=rfl
  change historyCost n j β α (_,fixedRootMap n j 1 _)=_
  rw [he,hu]
  rfl

lemma score_eq_jointDerivative (n j : ℕ) (β α : ℝ) (A : WilsonHaarSchurResponse.CoarseTangent n)
    (m B : HistoryTangent n j) :
    WilsonHaarSchurResponse.score n j β α 1 A m B=
      fderiv ℝ (jointTranslatedCost n j β α B) 0 (Sum.elim A m) :=by
  have hd1:=deriv_ray ((contDiff_jointTranslatedCost n j β α B).differentiable (by simp))
    (0 : JointIndex n j→Vector) (Sum.elim A m) 0
  simp only [zero_add,zero_smul] at hd1
  have he : (fun t : ℝ=>jointTranslatedCost n j β α B (t • Sum.elim A m))=
      fun t=>WilsonHaarSchurResponse.cost n j β α 1 A m (t,B):=
    funext (jointTranslatedCost_ray n j β α B m A)
  rw [he] at hd1
  have hd2:=deriv_ray ((contDiff_translatedCost_all n j β α 1 A m).differentiable (by simp))
    ((0:ℝ),B) ((1:ℝ),(0 : HistoryTangent n j)) 0
  have hh : deriv (fun t : ℝ=>WilsonHaarSchurResponse.cost n j β α 1 A m (t,B)) 0=
      WilsonHaarSchurResponse.score n j β α 1 A m B :=by
    simpa [WilsonHaarSchurResponse.score] using hd2
  exact hh.symm.trans hd1

lemma score_colour_sum (n j : ℕ) (β α : ℝ) (A : WilsonHaarSchurResponse.CoarseTangent n)
    (m B : HistoryTangent n j) :
    WilsonHaarSchurResponse.score n j β α 1 A m B=
      ∑k : Fin 3,WilsonHaarSchurResponse.score n j β α 1
        (axisField k (fun l=>A l k)) (axisField k (fun i=>m i k)) B :=by
  rw [score_eq_jointDerivative]
  simp_rw [score_eq_jointDerivative]
  rw [←map_sum]
  congr 1
  have he:=axisField_sum (Sum.elim A m : JointIndex n j→Vector)
  have hr (k : Fin 3) : axisField k (fun i=>(Sum.elim A m i) k)=
      Sum.elim (axisField k (fun l=>A l k)) (axisField k (fun i=>m i k)) :=by
    funext i
    cases i <;> rfl
  simp_rw [hr] at he
  exact he.symm

lemma score_sameColour_hessian_zero (n j : ℕ) (β α : ℝ) (A : WilsonHaarSchurResponse.CoarseTangent n)
    (m : HistoryTangent n j) (k : Fin 3) (b c : NoiseIndex n j→ℝ) :
    fderiv ℝ (fderiv ℝ (WilsonHaarSchurResponse.score n j β α 1 A m)) 0
      (axisField k b) (axisField k c)=0 :=by
  have he : WilsonHaarSchurResponse.score n j β α 1 A m=
      fun B=>∑i : Fin 3,WilsonHaarSchurResponse.score n j β α 1
        (axisField i (fun l=>A l i)) (axisField i (fun l=>m l i)) B :=
    funext (score_colour_sum n j β α A m)
  rw [he,hessian_sum _ (fun i=>(contDiff_score_all n j β α 1 _ _).of_le (by simp))]
  simp only [score_axis_hessian_zero,Finset.sum_const_zero]

lemma actual_score_quadratic_normalForm {α β : ℝ} (hα : 0≤α) (hβ : 0≤β)
    (n j : ℕ) (A : WilsonHaarSchurResponse.CoarseTangent n) (m : HistoryTangent n j) :
    ∃C : Fin 3→HistoryTangent n j→L[ℝ] (NoiseIndex n j→ℝ),
      (∀k b,C k (axisField k b)=0) ∧
      quadraticCorrection (fixedChartCost n j β α 1) C 0=0 ∧
      fderiv ℝ (quadraticCorrection (fixedChartCost n j β α 1) C) 0=0 ∧
      (∀B : HistoryTangent n j,fderiv ℝ (fderiv ℝ
        (WilsonHaarSchurResponse.score n j β α 1 A m+quadraticCorrection (fixedChartCost n j β α 1) C)) 0 B B=0) :=by
  have hflat : SU2WilsonAssembly.ScaleTwo.totalAction n (1 : Field n)=0 :=by
    simp [SU2WilsonAssembly.ScaleTwo.totalAction_apply,holonomy,
      SU2WilsonAssembly.Periodic.potential_one]
  apply exists_score_quadratic_normalForm _ _ (contDiff_fixedChartCost n j β α 1)
    ((contDiff_score_all n j β α 1 A m).of_le (by simp))
    (fixedChartCost_first_zero hα hβ n j 1 hflat)
  · intro B
    exact (mul_nonneg hβ (sq_nonneg _)).trans (fixedChartCost_hessian_lower hα hβ n j 1 hflat B)
  · exact fixedChartCost_halfTurn n j β α
  · exact score_sameColour_hessian_zero n j β α A m

lemma actual_quadratic_corrected_hessian (n j : ℕ) (β α : ℝ) (V : Field n)
    (A : WilsonHaarSchurResponse.CoarseTangent n) (m : HistoryTangent n j)
    (C : Fin 3→HistoryTangent n j→L[ℝ] (NoiseIndex n j→ℝ)) :
    fderiv ℝ (fderiv ℝ (WilsonHaarSchurResponse.freeEnergyRay n j β α V A)) 0 1 1=
      (∫B,WilsonHaarSchurResponse.contact n j β α V A m B+
        2*fieldDerivative C (WilsonHaarSchurResponse.score n j β α V A m) B+
          fieldDerivative C (quadraticCorrection (fixedChartCost n j β α V) C) B
        ∂WilsonHaarSchurResponse.law n j β α V)-
      _root_.ProbabilityTheory.covariance
        (WilsonHaarSchurResponse.score n j β α V A m+quadraticCorrection (fixedChartCost n j β α V) C)
        (WilsonHaarSchurResponse.score n j β α V A m+quadraticCorrection (fixedChartCost n j β α V) C)
        (WilsonHaarSchurResponse.law n j β α V) :=by
  let H:=fixedChartCost n j β α V
  let f:=WilsonHaarSchurResponse.score n j β α V A m
  have hH:ContDiff ℝ ω H:=contDiff_fixedChartCost n j β α V
  let : IsProbabilityMeasure (law H):=law_probability H hH.continuous
  have hf:ContDiff ℝ 1 f:=(contDiff_score_all n j β α V A m).of_le (by simp)
  have hU:ContDiff ℝ 1 (quadraticCorrection H C):=(contDiff_quadraticCorrection H hH C).of_le (by simp)
  have hCi:Integrable (WilsonHaarSchurResponse.contact n j β α V A m) (law H):=
    (law_memLp H _ (WilsonHaarSchurResponse.contact_continuous n j β α V A m) 1).integrable (by norm_num)
  have hDi:Integrable (fieldDerivative C f) (law H):=
    (law_memLp H _ (continuous_fieldDerivative C f hf) 1).integrable (by norm_num)
  have hDUi:Integrable (fieldDerivative C (quadraticCorrection H C)) (law H):=
    (law_memLp H _ (continuous_fieldDerivative C _ hU) 1).integrable (by norm_num)
  have hh:=corrected_quadratic_covariance H f hH hf C
  rw [law_fixedChartCost] at hh hCi hDi hDUi
  rw [WilsonHaarSchurResponse.hessian_actual,hh]
  have he1:=integral_add (hCi.add (hDi.const_mul 2)) hDUi
  have he2:=integral_add hCi (hDi.const_mul 2)
  dsimp only [Pi.add_apply,H,f] at he1 he2
  rw [he1,he2,integral_const_mul]
  ring

namespace QuadraticTrace
open WilsonConditionalKinetic WilsonCurrentWard
open Mettapedia.ProbabilityTheory.LocalConvexity

/-- The actual primitive curved Wilson law supplies a positive coefficient form.
The original thermal threshold precedes volume and retained fields. This is
an origin coefficient theorem, not a generated-law variance estimate. -/
theorem primitive_regularized_lower {α p β : ℝ} (hα : 0<α) (hp : 0≤p) (hβ : 0<β)
    (hlarge : thermalThreshold α p≤β) (n : ℕ) (V : Field n)
    (hV : ∀q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (A : Tangent n) :
    (β*kineticRate α/4+2/3)*mass A≤regularizedForm (fixedChartCost n 0 β α V) A A :=by
  let H : Tangent n→ℝ:=fun B=>fixedChartCost n 0 β α V B
  have hH : ContDiff ℝ ω H:=contDiff_fixedChartCost n 0 β α V
  have hf : ContDiffAt ℝ 2 (fun t : ℝ=>H (t • A)) 0:=
    ((hH.comp (by fun_prop : ContDiff ℝ ω (fun t : ℝ=>t • A))).of_le (by norm_num)).contDiffAt
  have hg : ContDiffAt ℝ 2 (fun t : ℝ=>∑i,haarPotential (t • A i)) 0:=
    ContDiffAt.sum (fun i _=>contDiffAt_haarPotential_line (A i))
  have hsplit : deriv (deriv (fun t : ℝ=>fixedLogHamiltonian n 0 β α V (t • A))) 0=
      deriv (deriv (fun t : ℝ=>H (t • A))) 0+(2/3:ℝ)*mass A :=by
    change deriv (deriv (fun t : ℝ=>H (t • A)+∑i,haarPotential (t • A i))) 0=_
    have he:=iteratedDeriv_add (n:=2) hf hg
    simp only [iteratedDeriv_succ',iteratedDeriv_zero] at he
    change deriv (deriv ((fun t : ℝ=>H (t • A))+(fun t : ℝ=>∑i,haarPotential (t • A i)))) 0=_
    rw [he,WilsonCurrentWard.selectedHaar_ray_second]
    rfl
  have hh:=thermal_logHamiltonian_gap hα hp hβ hlarge n V 0 A
    (fun i=>by simpa only [Pi.zero_apply,norm_zero] using (regularRadius_pos hα).le) hV
  simp only [zero_add] at hh
  rw [hsplit] at hh
  have hd:=deriv2_ray (hH.of_le (by norm_num)) (0 : Tangent n) A (0 : ℝ)
  simp only [zero_smul,add_zero,zero_add] at hd
  change deriv (deriv (fun t : ℝ=>H (t • A))) 0=fderiv ℝ (fderiv ℝ H) 0 A A at hd
  rw [hd] at hh
  change (β*kineticRate α/4)*mass A≤_ at hh
  simp only [regularizedForm,_root_.add_apply,_root_.smul_apply,smul_eq_mul,
    massPairL_apply,real_inner_self_eq_norm_sq]
  change (β*kineticRate α/4+2/3)*mass A≤fderiv ℝ (fderiv ℝ H) 0 A A+(4/3:ℝ)*mass A
  linarith only [hh]

theorem primitive_regularized_pos {α p β : ℝ} (hα : 0<α) (hp : 0≤p) (hβ : 0<β)
    (hlarge : thermalThreshold α p≤β) (n : ℕ) (V : Field n)
    (hV : ∀q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (A : Tangent n) (hA : A≠0) : 0<regularizedForm (fixedChartCost n 0 β α V) A A :=by
  have hh:=primitive_regularized_lower hα hp hβ hlarge n V hV A
  have hm : 0<mass A:=(mass_pos_iff A).mpr hA
  have hr : 0<β*kineticRate α/4+2/3:=by positivity [kineticRate_pos hα]
  exact (mul_pos hr hm).trans_le hh

theorem primitive_full_normalForm {α p β : ℝ} (hα : 0<α) (hp : 0≤p) (hβ : 0<β)
    (hlarge : thermalThreshold α p≤β) (n : ℕ) (V : Field n)
    (hV : ∀q : Plaquette 4 n,
      ‖quaternion (holonomy (fun i=>V (linkAt q i)))-1‖≤p/Real.sqrt β)
    (f : Tangent n→ℝ) (hf : ContDiff ℝ 2 f) :
    let H : Tangent n→ℝ:=fun B=>fixedChartCost n 0 β α V B
    fderiv ℝ (fderiv ℝ (f+matrixCorrection (ι:=RootIndex n) H
      (normalFormMatrix (ι:=RootIndex n) H f))) 0=0 :=by
  let H : Tangent n→ℝ:=fun B=>fixedChartCost n 0 β α V B
  have hH : ContDiff ℝ ω H:=contDiff_fixedChartCost n 0 β α V
  have hpos : ∀A : Tangent n,A≠0→0<regularizedForm H A A:=
    primitive_regularized_pos hα hp hβ hlarge n V hV
  exact (full_normalForm (ι:=RootIndex n) H f hH hf hpos).2.2.1

end QuadraticTrace

end ActualSmooth

end Mettapedia.QuantumTheory.YangMills.WilsonHaarCompensation
