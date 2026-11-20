/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonKernelGlobalBudget
import Mettapedia.QuantumTheory.YangMills.WilsonFlatKineticComparison

/-!
# A kinetic bound for the radial subtraction of the Wilson normalizer

For sixteen unit quaternion paths and their tangent velocities, the squared
radial mean response is bounded by path dispersion times centered velocity
energy. Consequently the radial subtraction in the exact log-normalizer
Hessian is at most eight times the width, dispersion and that energy, when
the mean norm is at least one half. The radial acceleration contact remains
explicit. The derivative energy consists of actual ordered-path responses;
it is not replaced by an unweighted link mass or an assumed generated form.

The local curvature coefficient is 4096. Plaquette chords at most theta
on the implementing neighborhood give radial subtraction at most
`2^19*s*theta^2` times centered path-velocity energy for theta<=1/512.
At the frozen width this is an `O(p^2/beta)` relative row-energy debit.
Linearization of the nonlinear dispersion witness at any locally flat
background bounds the row energy by 256 times local curvature-derivative
energy. Summing gives coefficient `2^18`, including noncentral flat torus
holonomy, without a gauge choice or a counting-metric gap.
The comparison of these rows with the full generated kinetic form, the
bad-mean complement, posterior score variance and collar partition ratio
remain separate estimates. No Brownian-clock construction is assumed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
open Finset Set Filter
open scoped Classical Quaternion Topology ContDiff InnerProductSpace
namespace Mettapedia.QuantumTheory.YangMills.WilsonKernelRadialKinetic
open SU2WilsonCoordinates SU2WilsonBlockPilot SU2WilsonBlockIntegration
open SU2WilsonAveragedCurvature SU2WilsonAveragedPaths SU2WilsonAveragedClassical
open SU2WilsonAveragedKernel SU2WilsonAveragedNormalizerHessian SU2WilsonAveragedNormalizerExtraction
open StrongCouplingCrossing WilsonDyadicGeometry

def velocityEnergy (w : SU2WilsonAveragedCurvature.PathIndex→ℍ) : ℝ :=
  (1/16:ℝ)*∑i,‖w i-average w‖^2

lemma velocityEnergy_nonneg (w : SU2WilsonAveragedCurvature.PathIndex→ℍ) :
    0≤velocityEnergy w:=by unfold velocityEnergy;positivity

private lemma sum_eq_sixteen_average (a : SU2WilsonAveragedCurvature.PathIndex→ℍ) :
    ∑i,a i=(16:ℝ) • average a := by simp only [average,smul_smul];norm_num

lemma velocityEnergy_eq (a : SU2WilsonAveragedCurvature.PathIndex→ℍ) :
    velocityEnergy a=(1/16:ℝ)*∑i,‖a i‖^2-‖average a‖^2 := by
  have hc : Fintype.card SU2WilsonAveragedCurvature.PathIndex=16:=by decide
  have hi : (∑i,inner ℝ (a i) (average a))=16*‖average a‖^2 := by
    rw [←sum_inner,sum_eq_sixteen_average,real_inner_smul_left,real_inner_self_eq_norm_sq]
  simp only [velocityEnergy,norm_sub_sq_real,sum_add_distrib,sum_sub_distrib,
    ←mul_sum,sum_const,card_univ,hc,nsmul_eq_mul,hi]
  norm_num only [Nat.cast_ofNat]
  ring

lemma velocityEnergy_unit_eq (a : SU2WilsonAveragedCurvature.PathIndex→ℍ)
    (ha : ∀i,‖a i‖=1) : velocityEnergy a=1-‖average a‖^2 := by
  have hc : Fintype.card SU2WilsonAveragedCurvature.PathIndex=16:=by decide
  rw [velocityEnergy_eq]
  simp only [ha,one_pow,sum_const,card_univ,hc,nsmul_eq_mul]
  norm_num

/-- Tangency removes the constant-velocity component exactly. This is a
relative derivative-energy bound even when the individual velocities are large. -/
theorem radial_response_sq_le (a w : SU2WilsonAveragedCurvature.PathIndex→ℍ)
    (ha : ∀i,‖a i‖=1) (ht : ∀i,inner ℝ (a i) (w i)=0) :
    (inner ℝ (average a) (average w))^2≤
      (1-‖average a‖^2)*velocityEnergy w := by
  have hc : Fintype.card SU2WilsonAveragedCurvature.PathIndex=16:=by decide
  have he:=velocityEnergy_unit_eq a ha
  have hi : (∑i,inner ℝ (a i-average a) (w i-average w))=
      -16*inner ℝ (average a) (average w) := by
    have hl : (∑i,inner ℝ (a i) (average w))=16*inner ℝ (average a) (average w) := by
      rw [←sum_inner,sum_eq_sixteen_average,real_inner_smul_left]
    have hr : (∑i,inner ℝ (average a) (w i))=16*inner ℝ (average a) (average w) := by
      rw [←inner_sum,sum_eq_sixteen_average,real_inner_smul_right]
    simp only [inner_sub_left,inner_sub_right,sum_sub_distrib,ht,sum_const_zero,hl,hr,
      sum_const,card_univ,hc,nsmul_eq_mul]
    norm_num only [Nat.cast_ofNat]
    ring
  have hp (i : SU2WilsonAveragedCurvature.PathIndex) :
      (inner ℝ (a i-average a) (w i-average w))^2≤
        ‖a i-average a‖^2*‖w i-average w‖^2 := by
    have hh:=sq_le_sq₀ (abs_nonneg (inner ℝ (a i-average a) (w i-average w)))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr
      (abs_real_inner_le_norm (a i-average a) (w i-average w))
    simpa only [sq_abs,mul_pow] using hh
  have hh:=sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset SU2WilsonAveragedCurvature.PathIndex)
    (fun i _=>sq_nonneg ‖a i-average a‖) (fun i _=>sq_nonneg ‖w i-average w‖)
    (fun i _=>hp i)
  rw [hi] at hh
  have hm (b : SU2WilsonAveragedCurvature.PathIndex→ℍ) :
      (∑i,‖b i-average b‖^2)=16*velocityEnergy b := by unfold velocityEnergy;ring
  rw [hm a,hm w,he] at hh
  nlinarith only [hh]

/-- The sign is retained. No positivity of the radial subtraction is assumed. -/
def radialSubtraction (s r d : ℝ) : ℝ :=
  (s*SU2WilsonAveragedHessian.radialMean s r/r-s^2*radialVariance (s*r))*d^2

theorem radial_subtraction_le {s : ℝ} (hs : 0≤s)
    (a w : SU2WilsonAveragedCurvature.PathIndex→ℍ)
    (ha : ∀i,‖a i‖=1) (ht : ∀i,inner ℝ (a i) (w i)=0)
    (hr : (1/2:ℝ)≤‖average a‖) :
    radialSubtraction s ‖average a‖ (inner ℝ (average a) (average w)/‖average a‖)≤
      8*s*(1-‖average a‖^2)*velocityEnergy w := by
  let r:=‖average a‖
  let z:=inner ℝ (average a) (average w)
  let F:=1-r^2
  let E:=velocityEnergy w
  have hr0 : 0<r:=by change 1/2≤r at hr;linarith only [hr]
  have hF : 0≤F := by
    have hh:=norm_average_le_one a (fun i=>(ha i).le)
    dsimp [F,r]
    nlinarith only [hh,norm_nonneg (average a)]
  have hE : 0≤E:=velocityEnergy_nonneg w
  have hresp : z^2≤F*E:=radial_response_sq_le a w ha ht
  have hcoef : s*SU2WilsonAveragedHessian.radialMean s r/r-s^2*radialVariance (s*r)≤s/r := by
    have hm:=mul_le_mul_of_nonneg_left (SU2WilsonAveragedHessian.radialMean_le_one s r) hs
    have hv:=mul_nonneg (sq_nonneg s) (radialVariance_nonneg (s*r))
    have hd:=div_le_div_of_nonneg_right hm hr0.le
    exact (sub_le_self _ hv).trans (by simpa only [mul_one] using hd)
  have hpow : (1/8:ℝ)≤r^3 := by
    have hh:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hr 3
    norm_num at hh
    exact hh
  calc
    _≤(s/r)*(z/r)^2:=mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    _=(s/r^3)*z^2:=by field_simp
    _≤(s/r^3)*(F*E):=mul_le_mul_of_nonneg_left hresp (by positivity)
    _≤8*s*F*E:=by
      have hh:=mul_le_mul_of_nonneg_left hpow (mul_nonneg hs (mul_nonneg hF hE))
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (pow_pos hr0 3)).mpr
      nlinarith only [hh]

/-- Exact splitting of the log-normalizer's second response. The first
response applied to the mean acceleration is retained explicitly. -/
theorem logZ_curve_second_split {f : ℝ→ℍ} (hf : ContDiff ℝ 2 f) {x : ℝ}
    (hne : f x≠0) (s : ℝ) :
    deriv (deriv (fun t=>Real.log (Z s (f t)))) x=
      (s*SU2WilsonAveragedHessian.radialMean s ‖f x‖/‖f x‖)*
        (‖deriv f x‖^2+inner ℝ (f x) (deriv (deriv f) x))-
      radialSubtraction s ‖f x‖ (inner ℝ (f x) (deriv f x)/‖f x‖) := by
  let r:=fun t=>‖f t‖
  have hd (t : ℝ) : HasDerivAt f (deriv f t) t:=
    (hf.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hn:=SU2WilsonAveragedHessian.hasDerivAt_norm (hd x) hne
  have hn2:=hasDerivAt_deriv_norm_general hf hne
  have hm:=((hasDerivAt_radialMean_variance s (r x)).comp x hn).const_mul s
  have hh:=hm.mul hn2
  have he : (fun t=>s*SU2WilsonAveragedHessian.radialMean s (r t)*deriv r t)=ᶠ[𝓝 x]
      deriv (fun t=>Real.log (Z s (f t))) := by
    filter_upwards [hf.continuous.continuousAt.eventually_ne hne] with t ht
    have hnt:=SU2WilsonAveragedHessian.hasDerivAt_norm (hd t) ht
    have hlog:=(SU2WilsonAveragedHessian.hasDerivAt_log_radialZ s ‖f t‖).comp t hnt
    have heq : (fun t=>Real.log (Z s (f t)))=
        fun t=>Real.log (SU2WilsonAveragedHessian.radialZ s ‖f t‖) := by
      funext t
      rw [Z_eq_radial]
      rfl
    rw [heq]
    simpa only [Function.comp_def,r,hnt.deriv] using hlog.deriv.symm
  have h:=hh.congr_of_eventuallyEq he.symm
  rw [h.deriv,hn.deriv]
  dsimp only [r,radialSubtraction,Function.comp_def]
  field_simp [norm_ne_zero_iff.mpr hne]
  ring

private lemma unit_curve_tangent {P : ℝ→ℍ} (hP : ContDiff ℝ 2 P)
    (hunit : ∀t,‖P t‖=1) (x : ℝ) : inner ℝ (P x) (deriv P x)=0 := by
  have h:=((hP.differentiable (by norm_num)).differentiableAt.hasDerivAt (x:=x)).norm_sq
  have he : (fun t=>‖P t‖^2)=fun _ : ℝ=>(1:ℝ):=by funext t;rw [hunit t];norm_num
  rw [he] at h
  have hh:=h.unique (hasDerivAt_const x (1:ℝ))
  linarith only [hh]

/-- The dispersion response is differentiated along the actual mean curve. -/
lemma hasDerivAt_mean_dispersion (P : SU2WilsonAveragedCurvature.PathIndex→ℝ→ℍ)
    (hP : ∀i,ContDiff ℝ 2 (P i)) (x : ℝ) :
    HasDerivAt (fun t=>1-‖SU2WilsonAveragedHessian.meanCurve P t‖^2)
      (-2*inner ℝ (SU2WilsonAveragedHessian.meanCurve P x)
        (average (fun i=>deriv (P i) x))) x := by
  have hf:=SU2WilsonAveragedHessian.contDiff_meanCurve P hP
  have hh:=((hf.differentiable (by norm_num)).differentiableAt.hasDerivAt (x:=x)).norm_sq
  have he:=SU2WilsonAveragedHessian.deriv_meanCurve P
    (fun i=>(hP i).differentiable (by norm_num)) x
  have h:=hh.const_sub 1
  rw [he] at h
  simpa only [average,neg_mul] using h

/-- The one-cell squared-response constant is four in the centered
path-derivative energy. No counting-metric gap is used. -/
theorem mean_dispersion_deriv_sq_le (P : SU2WilsonAveragedCurvature.PathIndex→ℝ→ℍ)
    (hP : ∀i,ContDiff ℝ 2 (P i)) (hunit : ∀i t,‖P i t‖=1) (x : ℝ) :
    (deriv (fun t=>1-‖SU2WilsonAveragedHessian.meanCurve P t‖^2) x)^2≤
      4*(1-‖SU2WilsonAveragedHessian.meanCurve P x‖^2)*
        velocityEnergy (fun i=>deriv (P i) x) := by
  rw [(hasDerivAt_mean_dispersion P hP x).deriv]
  have h:=radial_response_sq_le (fun i=>P i x) (fun i=>deriv (P i) x)
    (fun i=>hunit i x) (fun i=>unit_curve_tangent (hP i) (hunit i) x)
  change (inner ℝ (SU2WilsonAveragedHessian.meanCurve P x)
    (average (fun i=>deriv (P i) x)))^2≤
      (1-‖SU2WilsonAveragedHessian.meanCurve P x‖^2)*velocityEnergy (fun i=>deriv (P i) x) at h
  nlinarith only [h]

/-- A small dispersion makes the radial subtraction small in centered
path-velocity energy. No coordinate or mean-acceleration contact is dropped. -/
theorem mean_logZ_kinetic_lower {s : ℝ} (hs : 0≤s)
    (P : SU2WilsonAveragedCurvature.PathIndex→ℝ→ℍ)
    (hP : ∀i,ContDiff ℝ 2 (P i)) (hunit : ∀i t,‖P i t‖=1) (x : ℝ)
    (hr : (1/2:ℝ)≤‖SU2WilsonAveragedHessian.meanCurve P x‖) :
    (s*SU2WilsonAveragedHessian.radialMean s ‖SU2WilsonAveragedHessian.meanCurve P x‖/
      ‖SU2WilsonAveragedHessian.meanCurve P x‖)*
      (‖deriv (SU2WilsonAveragedHessian.meanCurve P) x‖^2+
        inner ℝ (SU2WilsonAveragedHessian.meanCurve P x)
          (deriv (deriv (SU2WilsonAveragedHessian.meanCurve P)) x))-
      8*s*(1-‖SU2WilsonAveragedHessian.meanCurve P x‖^2)*
        velocityEnergy (fun i=>deriv (P i) x)≤
    deriv (deriv (fun t=>Real.log (Z s (SU2WilsonAveragedHessian.meanCurve P t)))) x := by
  let f:=SU2WilsonAveragedHessian.meanCurve P
  have hf : ContDiff ℝ 2 f:=SU2WilsonAveragedHessian.contDiff_meanCurve P hP
  have hn : f x≠0:=norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hr)
  have he :=logZ_curve_second_split hf hn s
  have hvel : deriv f x=average (fun i=>deriv (P i) x) :=
    SU2WilsonAveragedHessian.deriv_meanCurve P (fun i=>(hP i).differentiable (by norm_num)) x
  have hh:=radial_subtraction_le hs (fun i=>P i x) (fun i=>deriv (P i) x)
    (fun i=>hunit i x) (fun i=>unit_curve_tangent (hP i) (hunit i) x) hr
  change radialSubtraction s ‖f x‖ (inner ℝ (f x) (average (fun i=>deriv (P i) x))/‖f x‖)≤_ at hh
  rw [←hvel] at hh
  change _≤deriv (deriv (fun t=>Real.log (Z s (f t)))) x
  rw [he]
  exact sub_le_sub_left hh _

lemma dispersion_le_curvature {n : ℕ} (U : Link 4 (doubleIndex n)→SU2) (l : Link 4 n) :
    1-‖mean U l‖^2≤512*neighborhoodAction U l := by
  have h:=normDefect_local U l
  nlinarith only [h,sq_nonneg (1-‖mean U l‖)]

def cellVelocityEnergy {n : ℕ} (U : ℝ→Link 4 (doubleIndex n)→SU2)
    (l : Link 4 n) (x : ℝ) : ℝ :=
  velocityEnergy (fun i=>deriv (fun t=>quaternion (path (U t) l i)) x)

/-- The actual log-normalizer lower bound uses physical local curvature and
the centered derivative energy of the same ordered paths. The mean
acceleration contact is explicit and has no asserted sign. -/
theorem cell_logZ_kinetic_lower {n : ℕ} {s : ℝ} (hs : 0≤s)
    (U : ℝ→Link 4 (doubleIndex n)→SU2)
    (hU : ∀e,ContDiff ℝ 2 (fun t=>quaternion (U t e))) (l : Link 4 n) (x : ℝ)
    (hr : (1/2:ℝ)≤‖mean (U x) l‖) :
    (s*SU2WilsonAveragedHessian.radialMean s ‖mean (U x) l‖/‖mean (U x) l‖)*
      (‖deriv (fun t=>mean (U t) l) x‖^2+
        inner ℝ (mean (U x) l) (deriv (deriv (fun t=>mean (U t) l)) x))-
      4096*s*neighborhoodAction (U x) l*cellVelocityEnergy U l x≤
    deriv (deriv (fun t=>Real.log (Z s (mean (U t) l)))) x := by
  let P:=fun (i : SU2WilsonAveragedCurvature.PathIndex) (t : ℝ)=>quaternion (path (U t) l i)
  have hP (i : SU2WilsonAveragedCurvature.PathIndex) : ContDiff ℝ 2 (P i):=
    SU2WilsonAveragedHessian.contDiff_path U hU l i
  have he : SU2WilsonAveragedHessian.meanCurve P=fun t=>mean (U t) l:=rfl
  have hh:=mean_logZ_kinetic_lower hs P hP (fun i t=>norm_quaternion _) x hr
  rw [he] at hh
  have hm:=mul_le_mul_of_nonneg_left (dispersion_le_curvature (U x) l)
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤8) hs) (velocityEnergy_nonneg (fun i=>deriv (P i) x)))
  change 8*s*cellVelocityEnergy U l x*(1-‖mean (U x) l‖^2)≤
    8*s*cellVelocityEnergy U l x*(512*neighborhoodAction (U x) l) at hm
  have hdebit : 8*s*(1-‖mean (U x) l‖^2)*cellVelocityEnergy U l x≤
      4096*s*neighborhoodAction (U x) l*cellVelocityEnergy U l x := by nlinarith only [hm]
  exact (sub_le_sub_left hdebit _).trans hh

open SU2WilsonAveragedFiniteEnergy

lemma neighborhoodAction_le_of_regular {n : ℕ} {θ : ℝ}
    (U : Link 4 (doubleIndex n)→SU2) (l : Link 4 n)
    (hU : ∀p∈meanCurvatureNeighborhood l,‖quaternion (holonomy (fun i=>U (linkAt p i)))-1‖≤θ) :
    neighborhoodAction U l≤128*θ^2 := by
  have hp (p : Plaquette 4 (doubleIndex n)) (h : p∈meanCurvatureNeighborhood l) :
      potential (holonomy (fun i=>U (linkAt p i)))≤θ^2/2 := by
    have hh:=pow_le_pow_left₀ (norm_nonneg _) (hU p h) 2
    rw [norm_quaternion_sub_one_sq] at hh
    linarith only [hh]
  calc
    _≤∑_p∈meanCurvatureNeighborhood l,θ^2/2:=sum_le_sum (fun p h=>hp p h)
    _=((meanCurvatureNeighborhood l).card:ℝ)*(θ^2/2):=by simp
    _≤256*(θ^2/2):=mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_meanCurvatureNeighborhood_le l) (by positivity)
    _=128*θ^2:=by ring

/-- Local physical regularity supplies the required mean annulus; constants
precede volume, width, background and every tangent path velocity. -/
theorem cell_radial_subtraction_le_regular {n : ℕ} {s θ : ℝ} (hs : 0≤s)
    (hθ : 0≤θ) (hsmall : θ≤1/512) (U : Link 4 (doubleIndex n)→SU2) (l : Link 4 n)
    (w : SU2WilsonAveragedCurvature.PathIndex→ℍ)
    (ht : ∀i,inner ℝ (quaternion (path U l i)) (w i)=0)
    (hU : ∀p∈meanCurvatureNeighborhood l,‖quaternion (holonomy (fun i=>U (linkAt p i)))-1‖≤θ) :
    radialSubtraction s ‖mean U l‖ (inner ℝ (mean U l) (average w)/‖mean U l‖)≤
      (2:ℝ)^19*s*θ^2*velocityEnergy w := by
  have hA:=neighborhoodAction_le_of_regular U l hU
  have hF:=(dispersion_le_curvature U l).trans (mul_le_mul_of_nonneg_left hA (by norm_num))
  have hθsq : θ^2≤(1/512:ℝ)^2:=pow_le_pow_left₀ hθ hsmall 2
  have hr : (1/2:ℝ)≤‖mean U l‖ := by
    have hn:=norm_nonneg (mean U l)
    nlinarith only [hF,hθsq,hn]
  have hh:=radial_subtraction_le hs (fun i=>quaternion (path U l i)) w
    (fun i=>norm_quaternion _) ht hr
  change radialSubtraction s ‖mean U l‖ (inner ℝ (mean U l) (average w)/‖mean U l‖)≤
    8*s*(1-‖mean U l‖^2)*velocityEnergy w at hh
  have hm:=mul_le_mul_of_nonneg_left hF
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤8) hs) (velocityEnergy_nonneg w))
  exact hh.trans (by nlinarith only [hm])

/-- The frozen calibration gives a curvature-squared thermal debit against
the same beta-normalized path-response energy, before volume and fields. -/
theorem cell_radial_subtraction_thermal {n : ℕ} {βStart β p : ℝ}
    (hStart : 0≤βStart) (hβ : 1≤β) (hp : 0≤p) (hwindow : βStart≤2*β)
    (hsmall : 262144*p^2≤β)
    (U : Link 4 (doubleIndex n)→SU2) (l : Link 4 n)
    (w : SU2WilsonAveragedCurvature.PathIndex→ℍ)
    (ht : ∀i,inner ℝ (quaternion (path U l i)) (w i)=0)
    (hU : ∀q∈meanCurvatureNeighborhood l,
      ‖quaternion (holonomy (fun i=>U (linkAt q i)))-1‖≤p/Real.sqrt β) :
    radialSubtraction (4*βStart) ‖mean U l‖
      (inner ℝ (mean U l) (average w)/‖mean U l‖)≤
      ((2:ℝ)^22*p^2/β)*(β*velocityEnergy w) := by
  have hβ0 : 0<β:=by linarith only [hβ]
  have hr : 0<Real.sqrt β:=Real.sqrt_pos.mpr hβ0
  have hrs : (Real.sqrt β)^2=β:=Real.sq_sqrt hβ0.le
  have hθ : p/Real.sqrt β≤1/512 := by
    apply (div_le_iff₀ hr).mpr
    nlinarith only [hsmall,hrs,hp,Real.sqrt_nonneg β]
  apply (cell_radial_subtraction_le_regular (by positivity) (div_nonneg hp hr.le)
    hθ U l w ht hU).trans
  have hs : 4*βStart≤8*β:=by linarith only [hwindow]
  have hh:=mul_le_mul_of_nonneg_right hs
    (mul_nonneg (sq_nonneg (p/Real.sqrt β)) (velocityEnergy_nonneg w))
  have hsimp : (p/Real.sqrt β)^2=p^2/β:=by rw [div_pow,hrs]
  rw [hsimp] at hh ⊢
  convert mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤2^19) using 1 <;> ring

private lemma coherent_of_unit_mean (a : SU2WilsonAveragedCurvature.PathIndex→ℍ)
    (ha : ∀i,‖a i‖=1) (hm : ‖average a‖=1) (i : SU2WilsonAveragedCurvature.PathIndex) :
    a i=average a := by
  have hz : velocityEnergy a=0:=by rw [velocityEnergy_unit_eq a ha,hm];norm_num
  have hs : (∑j,‖a j-average a‖^2)=0 := by unfold velocityEnergy at hz;linarith only [hz]
  have hi:=(sum_eq_zero_iff_of_nonneg
    (fun j (_ : j∈(univ : Finset SU2WilsonAveragedCurvature.PathIndex))=>sq_nonneg ‖a j-average a‖)).mp hs i (mem_univ i)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hi))

/-- Linearizing the global nonlinear dispersion witness at a locally flat
field gives a local curvature-row bound. Global torus holonomy is unrestricted. -/
theorem flat_cell_velocity_le_curvature {n : ℕ}
    (U : ℝ→Link 4 (doubleIndex n)→SU2)
    (hU : ∀e,ContDiff ℝ 2 (fun t=>quaternion (U t e))) (l : Link 4 n)
    (hflat : ∀p∈meanCurvatureNeighborhood l,holonomy (fun i=>U 0 (linkAt p i))=1) :
    cellVelocityEnergy U l 0≤256*∑p∈meanCurvatureNeighborhood l,
      ‖deriv (fun t=>quaternion (holonomy (fun i=>U t (linkAt p i)))) 0‖^2 := by
  let P:=fun (i : SU2WilsonAveragedCurvature.PathIndex) (t : ℝ)=>quaternion (path (U t) l i)
  let Q:=fun t=>mean (U t) l
  have hP (i : SU2WilsonAveragedCurvature.PathIndex) : ContDiff ℝ 2 (P i):=
    SU2WilsonAveragedHessian.contDiff_path U hU l i
  have hQ : ContDiff ℝ 2 Q:=SU2WilsonAveragedHessian.contDiff_meanCurve P hP
  have hA : neighborhoodAction (U 0) l=0 := by
    simp only [neighborhoodAction]
    apply sum_eq_zero
    intro p hp
    rw [hflat p hp]
    simp [SU2WilsonBlockIntegration.Thermal.potential_eq,scalar_eq_quaternion_re]
  have hnorm : ‖Q 0‖=1 := by
    have hd:=normDefect_local (U 0) l
    rw [hA] at hd
    exact le_antisymm (norm_mean_le _ _) (by linarith only [hd])
  have hzero (i : SU2WilsonAveragedCurvature.PathIndex) : P i 0-Q 0=0:=
    sub_eq_zero.mpr (coherent_of_unit_mean (fun i=>P i 0) (fun i=>norm_quaternion _) hnorm i)
  let w:=fun i=>deriv (P i) 0
  have hderivQ : deriv Q 0=average w:=
    SU2WilsonAveragedHessian.deriv_meanCurve P (fun i=>(hP i).differentiable (by norm_num)) 0
  have hlim (i : SU2WilsonAveragedCurvature.PathIndex) :
      Tendsto (fun t : ℝ=>‖P i t-Q t‖^2/t^2) (𝓝[≠] 0) (𝓝 (‖w i-average w‖^2)) := by
    have hd:=(hP i).differentiable (by norm_num) |>.differentiableAt.hasDerivAt (x:=(0:ℝ))
    have hq:=(hQ.differentiable (by norm_num)).differentiableAt.hasDerivAt (x:=(0:ℝ))
    rw [hderivQ] at hq
    have hh:=((hd.sub hq).tendsto_slope.norm.pow 2)
    simpa only [slope_def_module,Pi.sub_apply,sub_zero,hzero,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs,inv_pow,div_eq_mul_inv,mul_comm] using hh
  have hlimF : Tendsto (fun t : ℝ=>(1-‖Q t‖^2)/t^2) (𝓝[≠] 0)
      (𝓝 (cellVelocityEnergy U l 0)) := by
    have hh:=(tendsto_finsetSum univ (fun i _=>hlim i)).const_mul (1/16:ℝ)
    have he (t : ℝ) : 1-‖Q t‖^2=velocityEnergy (fun i=>P i t):=
      (velocityEnergy_unit_eq (fun i=>P i t) (fun i=>norm_quaternion _)).symm
    simp_rw [he]
    have hQt (t : ℝ) : Q t=average (fun i=>P i t):=rfl
    have heq : (fun t : ℝ=>velocityEnergy (fun i=>P i t)/t^2)=
        fun t=>(1/16:ℝ)*∑i,‖P i t-Q t‖^2/t^2 := by
      funext t
      simp only [velocityEnergy,hQt,←sum_div]
      ring
    rw [heq]
    exact hh
  have hlimA : Tendsto (fun t : ℝ=>neighborhoodAction (U t) l/t^2) (𝓝[≠] 0)
      (𝓝 ((1/2:ℝ)*∑p∈meanCurvatureNeighborhood l,
        ‖deriv (fun t=>quaternion (holonomy (fun i=>U t (linkAt p i)))) 0‖^2)) := by
    have hp (p : Plaquette 4 (doubleIndex n)) (hp : p∈meanCurvatureNeighborhood l) :
        Tendsto (fun t : ℝ=>potential (holonomy (fun i=>U t (linkAt p i)))/t^2)
          (𝓝[≠] 0) (𝓝 ((1/2:ℝ)*
            ‖deriv (fun t=>quaternion (holonomy (fun i=>U t (linkAt p i)))) 0‖^2)) := by
      have h0 : quaternion (holonomy (fun i=>U 0 (linkAt p i)))=1:=by rw [hflat p hp,quaternion_one]
      have hd:=(WilsonFlatKineticComparison.contDiffAt_holonomy U
        (fun e=>(hU e).contDiffAt) p).differentiableAt (by norm_num)
      have h:=((hd.hasDerivAt.tendsto_slope).norm.pow 2).const_mul (1/2:ℝ)
      apply h.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t≠0:=ht
      rw [SU2WilsonAveragedJets.scaled_potential ht0]
      simp only [slope_def_module,sub_zero,h0,SU2WilsonAveragedJets.scaled]
    simpa only [neighborhoodAction,sum_div,←mul_sum] using
      tendsto_finsetSum (meanCurvatureNeighborhood l) hp
  have h:=le_of_tendsto_of_tendsto hlimF (hlimA.const_mul 512)
    (Eventually.of_forall (fun t=>by
      have hh:=div_le_div_of_nonneg_right (dispersion_le_curvature (U t) l) (sq_nonneg t)
      simpa only [Q,mul_div_assoc] using hh))
  nlinarith only [h]

/-- All flat backgrounds, including noncentral torus holonomy, have the
same volume-independent curvature-row bound. No counting gap is assumed. -/
theorem flat_velocity_sum_le_curvature {n : ℕ}
    (U : ℝ→Link 4 (doubleIndex n)→SU2)
    (hU : ∀e,ContDiff ℝ 2 (fun t=>quaternion (U t e)))
    (hflat : ∀p : Plaquette 4 (doubleIndex n),holonomy (fun i=>U 0 (linkAt p i))=1) :
    (∑l : Link 4 n,cellVelocityEnergy U l 0)≤
      (2:ℝ)^18*WilsonFlatKineticComparison.curvatureJet U := by
  have h:=sum_le_sum (s:=univ) (fun l _=>flat_cell_velocity_le_curvature U hU l (fun p _=>hflat p))
  rw [←mul_sum] at h
  have hm:=sum_meanCurvatureNeighborhood_le
    (fun p : Plaquette 4 (doubleIndex n)=>
      ‖deriv (fun t=>quaternion (holonomy (fun i=>U t (linkAt p i)))) 0‖^2)
    (fun _=>sq_nonneg _)
  exact h.trans ((mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤256)).trans_eq
    (by unfold WilsonFlatKineticComparison.curvatureJet;ring))

end Mettapedia.QuantumTheory.YangMills.WilsonKernelRadialKinetic
