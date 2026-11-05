/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.QuadraticChartSchur
import Mettapedia.QuantumTheory.YangMills.WilsonRegularOutput
import Mettapedia.Analysis.SecondDerivative

/-!
# Variational lower bounds for regular Wilson output curvature

The complete quadratic primitive conditional Hessian H is positive on the
free input coordinates. For output rotation amplitudes c and frames a,
let L be the derivative of the actual linearized output score in those
coordinates. The unique lift m solves Hm=L, and

  Schur(c) = s * sum_l c_l^2 - H(m,m),  s=alpha*beta,

is the attained minimum of s*sum c_l^2 - 2 L(x) + H(x,x).
The product-ball quadratic law, with its full affine mean and frozen
exterior, satisfies Var(linear score) <= H(m,m). Consequently the genuine
negative-log derivative of `WilsonRegularOutput.outputRatio` is at least
Schur(c) minus its previously proved spatially summable counting error.
At the thermal cutoff the debit is epsilon*beta*sum c_l^2 above the explicit
threshold (K(p)*V4(eta/4)/epsilon)^2, with all Chart hypotheses retained.
No existence or positivity of an inverse is supplied as an assumption.

The exact joint ray retains the Wilson action, every normalized kernel and
the logarithmic Haar Jacobian. At every flat retained field it has a local
minimum at the aligned reference, so Schur(c)>=0, including nontrivial flat
holonomy and gauge zero directions. This proves the corresponding lower
bound -epsilon*beta*sum c_l^2 for the actual regular output curvature.

The input chart is fixed under output rotation. Agreement with the actual
primitive chart integrals uses the existing cutoff/2 radius and exterior
conditions. No unrestricted Haar reconstruction, positive physical kinetic
lower bound, curved generated-reference comparison, repeated-scale theorem
or dominance of the frozen RG spatial rate follows from these results.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
open MeasureTheory Finset Set
open scoped Classical Quaternion ContDiff Topology
namespace Mettapedia.QuantumTheory.YangMills.WilsonRegularSchur
open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonAveragedRooted
open WilsonRegularCovariance WilsonRegularComparison WilsonRegularOutput
open WilsonKernelOutputResponse WilsonGeneratedFisher WilsonConditionalCenter
open Mettapedia.ProbabilityTheory.LogConcave
open Mettapedia.ProbabilityTheory.QuadraticChartSchur
open Mettapedia.Analysis.QuadraticCompletion

abbrev Noise (R : Chart) := R.region → Vector
def hessian (R : Chart) : Noise R →L[ℝ] Noise R →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (zeroProfile R).hamiltonian) 0

lemma fullQuadratic_hessian_constant (R : Chart) (B C A : Tangent R.n) :
    fderiv ℝ (fderiv ℝ (fullHamiltonian R (fun _=>0))) B A A=
      fderiv ℝ (fderiv ℝ (fullHamiltonian R (fun _=>0))) C A A := by
  have he : fullHamiltonian R (fun _=>0)=(fun B=>∑f,quadraticTerm R f B) := by
    funext X
    simp only [fullHamiltonian,term,zero_mul,add_zero]
  rw [he,hessian_sum _ (quadraticTerm_smooth R) B A,
    hessian_sum _ (quadraticTerm_smooth R) C A]
  simp_rw [quadraticTerm_hessian]

lemma hessian_constant (R : Chart) (B A : Noise R) :
    fderiv ℝ (fderiv ℝ (zeroProfile R).hamiltonian) B A A=hessian R A A := by
  rw [(zeroProfile R).hessian]
  unfold hessian
  rw [(zeroProfile R).hessian]
  exact fullQuadratic_hessian_constant R _ _ _

lemma hessian_symm (R : Chart) (A B : Noise R) : hessian R A B=hessian R B A :=
  (zeroProfile R).smooth.contDiffAt.isSymmSndFDerivAt (by norm_num) A B

lemma hessian_positive (R : Chart) (A : Noise R) (hA : A≠0) : 0<hessian R A A := by
  have hn : ∃i,A i≠0 := by
    by_contra hh
    push Not at hh
    exact hA (funext hh)
  obtain ⟨i,hi⟩ := hn
  have hm : 0<∑j,‖A j‖^2 := sum_pos' (fun j _=>sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  have hc : 0<R.β*centerGap/2 := by positivity [centerGap_pos,show 0<R.β by linarith [R.coupling]]
  exact (mul_pos hc hm).trans_le ((zeroProfile R).lower 0 A)

lemma hessian_nonneg (R : Chart) (A : Noise R) : 0≤hessian R A A := by
  by_cases hA : A=0
  · simp [hA]
  · exact (hessian_positive R A hA).le

def source (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) : Noise R →L[ℝ] ℝ :=
  ∑l,(c l*(R.α*R.β)) • ((fderiv ℝ (meanPair R.n R.retained l
    (generator (a l)*quaternion (R.retained l))) 0).comp (insertCoordinates R.region))

def sourceOffset (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) : ℝ :=
  ∑l,c l*((R.α*R.β)*fderiv ℝ (meanPair R.n R.retained l
    (generator (a l)*quaternion (R.retained l))) 0 (freezeCoordinates R.region R.exterior 0))

def score (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) : C(WilsonRegularOutput.Space R,ℝ) :=
  ∑l,ContinuousMap.const (WilsonRegularOutput.Space R) (c l)*linearScore R l (a l)

lemma score_affine (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) (B : WilsonRegularOutput.Space R) :
    score R a c B=source R a c (closedBallPiInclusion R.r B)+sourceOffset R a c := by
  have he (X : Noise R) : freezeCoordinates R.region R.exterior X=
      insertCoordinates R.region X+freezeCoordinates R.region R.exterior 0 := by
    simp only [freezeCoordinates,map_zero,zero_add]
  simp only [score,ContinuousMap.sum_apply,ContinuousMap.mul_apply,ContinuousMap.const_apply]
  unfold linearScore linearMark
  change (∑l,c l*((R.α*R.β)*fderiv ℝ (meanPair R.n R.retained l _) 0
    (freezeCoordinates R.region R.exterior (closedBallPiInclusion R.r B))))=_
  rw [he]
  simp only [source,sourceOffset,_root_.sum_apply,_root_.smul_apply,
    ContinuousLinearMap.comp_apply,smul_eq_mul,map_add,mul_add,sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro l hl
  ring

lemma exists_unique_lift (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) :
    ∃! m : Noise R,hessian R m=source R a c :=
  exists_unique_stationary (hessian R) (hessian_positive R) (source R a c)

def lift (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) : Noise R :=
  (exists_unique_lift R a c).exists.choose
lemma lift_stationary (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) :
    hessian R (lift R a c)=source R a c :=
  (exists_unique_lift R a c).exists.choose_spec

def schur (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) : ℝ :=
  (R.α*R.β)*(∑l,c l^2)-hessian R (lift R a c) (lift R a c)

lemma schur_cost_split (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) (X : Noise R) :
    (R.α*R.β)*(∑l,c l^2)-2*source R a c X+hessian R X X=
      schur R a c+hessian R (X-lift R a c) (X-lift R a c) :=
  cost_split (hessian R) (hessian_symm R) (source R a c) _ (lift_stationary R a c) _ X

lemma schur_le_cost (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) (X : Noise R) :
    schur R a c≤(R.α*R.β)*(∑l,c l^2)-2*source R a c X+hessian R X X := by
  rw [schur_cost_split]
  exact le_add_of_nonneg_right (hessian_nonneg R _)

lemma schur_lower (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) {k : ℝ}
    (hk : ∀X : Noise R,k≤(R.α*R.β)*(∑l,c l^2)-2*source R a c X+hessian R X X) :
    k≤schur R a c := by
  have hh := hk (lift R a c)
  simpa only [schur_cost_split,sub_self,map_zero,add_zero] using hh

theorem score_variance_le (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) :
    _root_.ProbabilityTheory.variance (score R a c) (zeroProfile R).system.law≤
      hessian R (lift R a c) (lift R a c) := by
  have h := affine_variance_le R.radius_pos (zeroProfile R).hamiltonian
    ((zeroProfile R).smooth.of_le (by norm_num)) (hessian R) (hessian_symm R)
    (hessian_positive R) (hessian_constant R) (source R a c) (sourceOffset R a c)
    (lift R a c) (lift_stationary R a c)
  have he := (zeroProfile R).measurePreserving.variance_fun_comp
    (f:=fun X=>source R a c X+sourceOffset R a c)
    ((source R a c).continuous.add continuous_const).aemeasurable
  have hf : (score R a c : WilsonRegularOutput.Space R→ℝ)=
      (fun B=>source R a c (closedBallPiInclusion R.r B)+sourceOffset R a c) :=
    funext (score_affine R a c)
  dsimp only [WilsonRegularOutput.Space,Profile.system] at *
  rw [hf,he]
  exact h

lemma quadraticResponse_form (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) :
    (∑l,∑m,c l*c m*quadraticResponse R a l m)=
      (R.α*R.β)*(∑l,c l^2)-_root_.ProbabilityTheory.variance (score R a c) (zeroProfile R).system.law := by
  have := (zeroProfile R).system.probability
  have hv := _root_.ProbabilityTheory.variance_fun_sum (fun l=>
    (zeroProfile R).system.memLp
      (ContinuousMap.const (WilsonRegularOutput.Space R) (c l)*linearScore R l (a l)) 2)
  dsimp only [WilsonRegularOutput.Space,Profile.system,SU2WilsonSmallField.Spatial.FiniteRangeGibbs.Field] at hv ⊢
  have he : (score R a c : WilsonRegularOutput.Space R→ℝ)=
      (fun B=>∑l,c l*linearScore R l (a l) B) := by
    funext B
    simp [score]
  rw [he]
  simp only [ContinuousMap.mul_apply,ContinuousMap.const_apply] at hv
  change _=∑l,∑m,_root_.ProbabilityTheory.covariance
    (fun B=>c l*linearScore R l (a l) B) (fun B=>c m*linearScore R m (a m) B) _ at hv
  rw [hv]
  simp only [_root_.ProbabilityTheory.covariance_const_mul_left,
    _root_.ProbabilityTheory.covariance_const_mul_right]
  unfold quadraticResponse
  simp only [mul_sub,sum_sub_distrib]
  congr 1
  · simp [pow_two,mul_sum,mul_comm,mul_left_comm]
  · apply sum_congr rfl
    intro l _
    apply sum_congr rfl
    intro m _
    dsimp only [Profile.system,SU2WilsonSmallField.Spatial.FiniteRangeGibbs.Field]
    ring

theorem quadraticResponse_ge_schur (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) :
    schur R a c≤∑l,∑m,c l*c m*quadraticResponse R a l m := by
  rw [quadraticResponse_form]
  exact sub_le_sub_left (score_variance_le R a c) _

theorem output_curvature_ge_schur (R : Chart)
    {r : ℝ} (hr : 0≤r) (hr1 : r≤1) (hR : R.r≤r)
    (hb : ∀i∉R.region,‖R.exterior i‖≤r)
    (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) :
    schur R a c-responseError R r*
      exponentialVolumeBound 4 (WilsonRegularCovariance.spatialRate/4)*
        (∑l,c l^2)≤
      deriv (deriv (fun t=>-Real.log (outputRatio R (rotation a c t R.retained)))) 0 := by
  have he := (abs_le.mp (output_curvature_comparison R hr hr1 hR hb a c)).1
  have hs := quadraticResponse_ge_schur R a c
  linarith only [he,hs]

theorem output_curvature_ge_schur_thermal (R : Chart)
    (hthermal : R.cutoff=R.p/Real.sqrt R.β) (hr1 : R.cutoff≤1)
    (hR : R.r≤R.cutoff) (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff)
    {ε : ℝ} (hε : 0<ε)
    (hβ : (thermalResponseConstant R.p*exponentialVolumeBound 4
      (WilsonRegularCovariance.spatialRate/4)/ε)^2≤R.β)
    (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) :
    schur R a c-ε*R.β*(∑l,c l^2)≤
      deriv (deriv (fun t=>-Real.log (outputRatio R (rotation a c t R.retained)))) 0 := by
  have he := (abs_le.mp (output_curvature_small R hthermal hr1 hR hb hε hβ a c)).1
  have hs := quadraticResponse_ge_schur R a c
  linarith only [he,hs]


open StrongCouplingCrossing SU2WilsonCoordinates SU2WilsonAveragedRooted
open WilsonRegularCovariance WilsonRegularComparison WilsonRegularOutput
open WilsonKernelOutputResponse WilsonGeneratedFisher WilsonConditionalCenter
open SU2WilsonAveragedPaths SU2WilsonAveragedBlock SU2WilsonAveragedClassical
open SU2WilsonAveragedNormalizer SU2WilsonAveragedSmallFieldHessian
open SU2WilsonAveragedHessian SU2WilsonAveragedKernel SU2WilsonAveragedNormalizerHessian
open Mettapedia.ProbabilityTheory.LogConcave
open Mettapedia.Analysis.QuadraticCompletion
open Mettapedia.Analysis
open scoped InnerProductSpace

lemma hessian_primitive (R : Chart) (A : Noise R) :
    hessian R A A=fderiv ℝ (fderiv ℝ (WilsonConditionalCenter.hamiltonian R.n R.β R.α R.retained))
      0 (insertCoordinates R.region A) (insertCoordinates R.region A) := by
  unfold hessian
  rw [(zeroProfile R).hessian]
  have he : fullHamiltonian R (fun _=>0)=(fun B=>∑f,quadraticTerm R f B) := by
    funext X
    simp only [fullHamiltonian,term,zero_mul,add_zero]
  change fderiv ℝ (fderiv ℝ (fullHamiltonian R (fun _=>0))) _ _ _=_
  rw [he,hessian_sum _ (quadraticTerm_smooth R)]
  simp_rw [quadraticTerm_hessian]
  rw [←hessian_sum _ (fun f=>WilsonConvexCompletion.completedTerm_smooth R.n R.β R.α
    R.cutoff_pos (R.cutoff_le.trans WilsonConvexCompletion.completionRadius_le) R.retained f)]
  have hg := ((WilsonConvexCompletion.completedHamiltonian_germ R.n R.β R.α R.cutoff_pos R.retained).fderiv (𝕜:=ℝ)).fderiv_eq (𝕜:=ℝ)
  exact congrArg (fun H=>H (insertCoordinates R.region A) (insertCoordinates R.region A)) hg

private lemma second_mul (f g : ℝ→ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    deriv (deriv (fun t=>f t*g t)) 0=
      f 0*deriv (deriv g) 0+2*deriv f 0*deriv g 0+deriv (deriv f) 0*g 0 := by
  have he : deriv (fun t=>f t*g t)=(fun t=>deriv f t*g t+f t*deriv g t) := by
    funext t
    exact deriv_mul (hf.differentiable (by norm_num) t) (hg.differentiable (by norm_num) t)
  rw [he]
  have hdf := (hf.differentiable (by norm_num) 0).hasDerivAt
  have hdg := (hg.differentiable (by norm_num) 0).hasDerivAt
  have hddf := hf.differentiable_deriv_two.differentiableAt.hasDerivAt (x:=(0:ℝ))
  have hddg := hg.differentiable_deriv_two.differentiableAt.hasDerivAt (x:=(0:ℝ))
  convert! ((hddf.mul hdg).add (hdf.mul hddg)).deriv using 1
  ring_nf

private lemma trig_second (f g : ℝ→ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hf0 : f 0=1) (hg0 : g 0=0) (c : ℝ) :
    deriv (deriv (fun t=>(1-Real.cos (c*t))*f t-Real.sin (c*t)*g t)) 0=
      c^2-2*c*deriv g 0 := by
  have hcos (t : ℝ) : HasDerivAt (fun t=>1-Real.cos (c*t)) (c*Real.sin (c*t)) t := by
    convert! (hasDerivAt_const t (1:ℝ)).sub (((hasDerivAt_id t).const_mul c).cos) using 1
    simp
    ring_nf
  have hsin (t : ℝ) : HasDerivAt (fun t=>Real.sin (c*t)) (c*Real.cos (c*t)) t := by
    convert! ((hasDerivAt_id t).const_mul c).sin using 1
    simp
    ring_nf
  have hdc : deriv (deriv (fun t=>1-Real.cos (c*t))) 0=c^2 := by
    rw [show deriv (fun t=>1-Real.cos (c*t))=(fun t=>c*Real.sin (c*t)) from funext (fun t=>(hcos t).deriv),
      ((hsin 0).const_mul c).deriv]
    simp [pow_two]
  have hds : deriv (deriv (fun t=>Real.sin (c*t))) 0=0 := by
    rw [show deriv (fun t=>Real.sin (c*t))=(fun t=>c*Real.cos (c*t)) from funext (fun t=>(hsin t).deriv)]
    simpa using ((((hasDerivAt_id (0:ℝ)).const_mul c).cos).const_mul c).deriv
  have hd := deriv_deriv_linearCombination (t:=0)
    ((show ContDiff ℝ 2 (fun t=>(1-Real.cos (c*t))*f t) by fun_prop).contDiffAt)
    ((show ContDiff ℝ 2 (fun t=>Real.sin (c*t)*g t) by fun_prop).contDiffAt) 1 (-1)
  simp only [one_mul,neg_one_mul,←sub_eq_add_neg] at hd
  rw [hd,second_mul _ f (by fun_prop) hf,second_mul _ g (by fun_prop) hg,
    hdc,hds,(hcos 0).deriv,(hsin 0).deriv,hf0,hg0]
  simp

def rotationShift (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ)
    (A : Tangent R.n) (t : ℝ) : ℝ := (R.α*R.β)*∑l,(
  (1-Real.cos (c l*t))*meanPair R.n R.retained l (quaternion (R.retained l)) (t • A)-
    Real.sin (c l*t)*meanPair R.n R.retained l (generator (a l)*quaternion (R.retained l)) (t • A))

lemma rotationShift_smooth (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ)
    (A : Tangent R.n) : ContDiff ℝ 2 (rotationShift R a c A) := by
  unfold rotationShift
  apply ContDiff.mul contDiff_const
  apply ContDiff.sum
  intro l _
  have h1 := ((meanPair_smooth R.n R.retained l (quaternion (R.retained l))).of_le
    (show (2:ℕ∞ω)≤ω by simp)).comp ((contDiff_id : ContDiff ℝ 2 (fun t : ℝ=>t)).smul_const A)
  have h2 := ((meanPair_smooth R.n R.retained l (generator (a l)*quaternion (R.retained l))).of_le
    (show (2:ℕ∞ω)≤ω by simp)).comp ((contDiff_id : ContDiff ℝ 2 (fun t : ℝ=>t)).smul_const A)
  exact ((contDiff_const.sub ((contDiff_const.mul contDiff_id).cos)).mul h1).sub
    (((contDiff_const.mul contDiff_id).sin).mul h2)

lemma rotationShift_second (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ)
    (A : Noise R) :
    deriv (deriv (rotationShift R a c (insertCoordinates R.region A))) 0=
      (R.α*R.β)*(∑l,c l^2)-2*source R a c A := by
  let F (l : Link 4 R.n) (t : ℝ) :=
    meanPair R.n R.retained l (quaternion (R.retained l)) (t • insertCoordinates R.region A)
  let G (l : Link 4 R.n) (t : ℝ) :=
    meanPair R.n R.retained l (generator (a l)*quaternion (R.retained l)) (t • insertCoordinates R.region A)
  have hF (l : Link 4 R.n) : ContDiff ℝ 2 (F l) :=
    ((meanPair_smooth R.n R.retained l _).of_le (by simp)).comp (contDiff_id.smul_const _)
  have hG (l : Link 4 R.n) : ContDiff ℝ 2 (G l) :=
    ((meanPair_smooth R.n R.retained l _).of_le (by simp)).comp (contDiff_id.smul_const _)
  have hF0 (l : Link 4 R.n) : F l 0=1 := by
    simp only [F,zero_smul,meanPair_zero,real_inner_self_eq_norm_sq,norm_quaternion,one_pow]
  have hG0 (l : Link 4 R.n) : G l 0=0 := by
    simp only [G,zero_smul,meanPair_zero]
    exact generator_pair_zero (a l) (R.retained l)
  have hder (l : Link 4 R.n) : deriv (G l) 0=
      fderiv ℝ (meanPair R.n R.retained l (generator (a l)*quaternion (R.retained l))) 0
        (insertCoordinates R.region A) := by
    have h := Mettapedia.Analysis.DirectionalTaylor.iteratedDeriv_line_eq
      (meanPair R.n R.retained l (generator (a l)*quaternion (R.retained l)))
      (meanPair_smooth R.n R.retained l (generator (a l)*quaternion (R.retained l))) 0
      (insertCoordinates R.region A) 0 1
    simpa only [G,iteratedDeriv_one,zero_add,zero_smul,iteratedFDeriv_one_apply] using h
  change deriv (deriv (fun t=>(R.α*R.β)*∑l,((1-Real.cos (c l*t))*F l t-Real.sin (c l*t)*G l t))) 0=_
  rw [deriv2_const_mul,deriv2_sum _ (by intro l;exact
    (((contDiff_const.sub ((contDiff_const.mul contDiff_id).cos)).mul (hF l)).sub
      (((contDiff_const.mul contDiff_id).sin).mul (hG l))).contDiffAt)]
  simp_rw [trig_second _ _ (hF _) (hG _) (hF0 _) (hG0 _) _,hder]
  simp only [source,_root_.sum_apply,_root_.smul_apply,ContinuousLinearMap.comp_apply,
    smul_eq_mul,sum_sub_distrib,mul_sub,mul_sum]
  congr 1
  apply sum_congr rfl
  intro l _
  ring_nf

def jointRay (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ)
    (A : Tangent R.n) (t : ℝ) : ℝ :=
  WilsonConditionalCenter.hamiltonian R.n R.β R.α R.retained (t • A)+rotationShift R a c A t

lemma jointRay_primitive (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ)
    (A : Tangent R.n) (t : ℝ) :
    jointRay R a c A t=
      R.β*SU2WilsonAssembly.ScaleTwo.totalAction (WilsonDyadicGeometry.doubleIndex R.n)
        (rootedChart R.n R.retained (t • A))+
      (∑l,relativeKernelCost (R.α*R.β) (mean (rootedChart R.n R.retained (t • A)) l)
        (rotation a c t R.retained l))+
      ∑i,haarPotential ((t • A) i) := by
  have hh : WilsonConditionalCenter.hamiltonian R.n R.β R.α R.retained (t • A)=
      R.β*SU2WilsonAssembly.ScaleTwo.totalAction (WilsonDyadicGeometry.doubleIndex R.n)
        (rootedChart R.n R.retained (t • A))+chartCorrection R.n R.β R.α R.retained (t • A) := by
    unfold chartCorrection WilsonConditionalCenter.hamiltonian
    ring_nf
  rw [jointRay,hh,chartCorrection_eq]
  simp_rw [relativeKernelCost_eq]
  simp only [rotation]
  simp_rw [pairing_flow]
  simp only [softPenalty,rotationShift,meanPair,pairing,tangentPair,
    mul_sum,sum_add_distrib,sum_sub_distrib,mul_sub,mul_add]
  ring_nf
  simp only [sum_add_distrib,sum_neg_distrib]
  ring_nf

lemma jointRay_smooth (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ)
    (A : Tangent R.n) : ContDiffAt ℝ 2 (jointRay R a c A) 0 := by
  have hh := contDiffAt_hamiltonian R.n R.β R.α R.retained 0
    (r:=0) (by norm_num) (by norm_num) (by simp)
  have hc : ContDiffAt ℝ 2 (fun t : ℝ=>t • A) 0 := by fun_prop
  have hh' : ContDiffAt ℝ 2 (WilsonConditionalCenter.hamiltonian R.n R.β R.α R.retained)
      ((fun t : ℝ=>t • A) 0) := by simpa only [zero_smul] using hh
  exact (hh'.comp 0 hc).add (rotationShift_smooth R a c A).contDiffAt

lemma jointRay_second (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ)
    (A : Noise R) :
    deriv (deriv (jointRay R a c (insertCoordinates R.region A))) 0=
      (R.α*R.β)*(∑l,c l^2)-2*source R a c A+hessian R A A := by
  have hh := contDiffAt_hamiltonian R.n R.β R.α R.retained 0
    (r:=0) (by norm_num) (by norm_num) (by simp)
  have hc : ContDiffAt ℝ 2 (fun t : ℝ=>t • insertCoordinates R.region A) 0 := by fun_prop
  have hh' : ContDiffAt ℝ 2 (WilsonConditionalCenter.hamiltonian R.n R.β R.α R.retained)
      ((fun t : ℝ=>t • insertCoordinates R.region A) 0) := by simpa only [zero_smul] using hh
  have hcomp := hh'.comp 0 hc
  unfold jointRay
  have he := deriv_deriv_add_of_contDiffAt hcomp
    (rotationShift_smooth R a c (insertCoordinates R.region A)).contDiffAt
  dsimp only [Function.comp_def] at he
  rw [he,rotationShift_second]
  have hj := deriv2_ray_at hh (insertCoordinates R.region A)
  simp only [zero_add] at hj
  rw [hj,←hessian_primitive]
  ring_nf

lemma jointRay_localMin_of_flat (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ)
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction R.n R.retained=0)
    (A : Tangent R.n) : IsLocalMin (jointRay R a c A) 0 := by
  have hs : 0≤R.α*R.β := by nlinarith [R.width_lower,R.coupling]
  have hz : jointRay R a c A 0=∑i : RootIndex R.n,haarPotential 0 := by
    rw [jointRay_primitive]
    simp only [zero_smul,rootedChart_zero,SU2WilsonAssembly.ScaleTwo.totalAction_referenceLift,
      hflat,mul_zero,rotation_zero,mean_referenceLift,Pi.zero_apply,zero_add]
    have hker (l : Link 4 R.n) : relativeKernelCost (R.α*R.β) (quaternion (R.retained l)) (R.retained l)=0 := by
      rw [relativeKernelCost_eq]
      simp [pairing,radialRemainder]
    simp_rw [hker]
    simp
  have ho : IsOpen {t : ℝ | ‖t • A‖<Real.pi} :=
    isOpen_lt (continuous_id.smul continuous_const).norm continuous_const
  have hn : ∀ᶠ t : ℝ in 𝓝 0,‖t • A‖<Real.pi := ho.mem_nhds (by simpa using Real.pi_pos)
  filter_upwards [hn] with t ht
  rw [hz,jointRay_primitive]
  have hW := mul_nonneg (show 0≤R.β by linarith [R.coupling])
    (SU2WilsonAssembly.ScaleTwo.totalAction_nonneg _ (rootedChart R.n R.retained (t • A)))
  have hK : 0≤∑l,relativeKernelCost (R.α*R.β) (mean (rootedChart R.n R.retained (t • A)) l)
      (rotation a c t R.retained l) := by
    apply sum_nonneg
    intro l _
    rw [relativeKernelCost_eq]
    exact add_nonneg (mul_nonneg hs (sub_nonneg.mpr
      ((abs_le.mp (abs_pairing_le _ _)).2)))
      (radialRemainder_nonneg hs (norm_mean_le _ l))
  have hH : (∑i : RootIndex R.n,haarPotential 0)≤∑i,haarPotential ((t • A) i) := by
    apply sum_le_sum
    intro i _
    exact haarPotential_minimum ((norm_le_pi_norm (t • A) i).trans_lt ht)
  linarith only [hW,hK,hH]

theorem schur_nonneg_of_flat (R : Chart) (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ)
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction R.n R.retained=0) :
    0≤schur R a c := by
  apply schur_lower
  intro A
  rw [←jointRay_second]
  exact second_derivative_nonneg_of_isLocalMin
    (jointRay_localMin_of_flat R a c hflat _) (jointRay_smooth R a c _).continuousAt

theorem output_curvature_flat_thermal (R : Chart)
    (hflat : SU2WilsonAssembly.ScaleTwo.totalAction R.n R.retained=0)
    (hthermal : R.cutoff=R.p/Real.sqrt R.β) (hr1 : R.cutoff≤1)
    (hR : R.r≤R.cutoff) (hb : ∀i∉R.region,‖R.exterior i‖≤R.cutoff)
    {ε : ℝ} (hε : 0<ε)
    (hβ : (thermalResponseConstant R.p*exponentialVolumeBound 4
      (WilsonRegularCovariance.spatialRate/4)/ε)^2≤R.β)
    (a : Link 4 R.n→Frame) (c : Link 4 R.n→ℝ) :
    -ε*R.β*(∑l,c l^2)≤
      deriv (deriv (fun t=>-Real.log (outputRatio R (rotation a c t R.retained)))) 0 := by
  have hh := output_curvature_ge_schur_thermal R hthermal hr1 hR hb hε hβ a c
  have hs := schur_nonneg_of_flat R a c hflat
  linarith only [hh,hs]

end Mettapedia.QuantumTheory.YangMills.WilsonRegularSchur
