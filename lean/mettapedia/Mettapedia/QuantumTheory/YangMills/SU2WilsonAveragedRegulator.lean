import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedNormalizerExtraction
import Mettapedia.QuantumTheory.YangMills.WilsonGaugeAverage
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Curvature-regulated responses of the normalized averaged Wilson kernel

The exact smooth remainder `gaussianRemainder` is measured against the
existing gauge-invariant local Wilson regulator. For `beta >= 1`,
`0 <= s <= 8 * beta` and a fixed `c > 0`, its value, first response and
second response have explicit bounds before the volume, fine field and
Lie algebra directions. Zero path means are included. The regulator is
held at the base field when taking responses.

The natural response weights are `1`, `beta^(-1/2)` and `beta^(-1)`.
With these weights the three local entries are bounded by constants
of order `1 / beta`; the first-response theorem is stated in squared
form. Ordered mixed rotations retain their multiplication order and
all acceleration contacts, including coincident links.

The summed second-response estimates use counting mass of the source.
They do not imply a Maxwell-relative estimate, a bound on the regulator
under a generated measure, a posterior curvature reserve or control
of derivatives beyond order two.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
open MeasureTheory Finset Set Filter
open scoped Quaternion Topology InnerProductSpace ContDiff
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRegulator
open SU2WilsonAveragedNormalizerExtraction
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedPaths
open SU2WilsonAveragedHessian SU2WilsonAveragedNormalizerHessian
open SU2WilsonAveragedNormalizer SU2WilsonAveragedClassical

/-- Unit-length path curves have no radial first response. -/
private lemma unitCurve_orthogonal {f : ℝ → ℍ} {x a : ℝ} (hf : UnitCurveJet f x a) :
    ⟪f x,deriv f x⟫_ℝ=0 := by
  have h:=((hf.smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt (x:=x)).norm_sq
  have he : (fun t=>‖f t‖^2)=(fun _ : ℝ=>(1:ℝ)) := by
    funext t;rw[hf.unit];norm_num
  rw[he] at h
  have hh:=h.unique (hasDerivAt_const x (1:ℝ))
  linarith only[hh]

private lemma meanCurve_norm_le (P : PathIndex → ℝ → ℍ) (a : PathIndex → ℝ) (x : ℝ)
    (hP : ∀i,UnitCurveJet (P i) x (a i)) : ‖meanCurve P x‖≤1 := by
  unfold meanCurve
  rw[norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/16)]
  calc
    _≤(1/16:ℝ)*∑i,‖P i x‖:=mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
    _=1:=by simp[(fun i=>(hP i).unit x),PathIndex,MaxwellAveragedBlock.Cell]

private lemma meanCurve_distance_sq_sum (P : PathIndex → ℝ → ℍ) (a : PathIndex → ℝ) (x : ℝ)
    (hP : ∀i,UnitCurveJet (P i) x (a i)) :
    (∑i,‖meanCurve P x-P i x‖^2)=16*(1-‖meanCurve P x‖^2) := by
  have hs : (∑i,P i x)=(16:ℝ) • meanCurve P x :=
    SU2WilsonAveragedCurvature.sum_eq_smul_average _
  simp_rw[norm_sub_sq_real,(fun i=>(hP i).unit x)]
  rw[sum_add_distrib,sum_sub_distrib,←mul_sum,←inner_sum,hs,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  norm_num[PathIndex,MaxwellAveragedBlock.Cell]
  ring

/-- Path disagreement pays the radial response of the mean. -/
private lemma meanCurve_radial_speed (P : PathIndex → ℝ → ℍ) (a : PathIndex → ℝ) (x : ℝ)
    (hP : ∀i,UnitCurveJet (P i) x (a i)) (hr : (1/2:ℝ)≤‖meanCurve P x‖) :
    (deriv (fun t=>‖meanCurve P t‖) x)^2≤
      8*(1-‖meanCurve P x‖)*((1/16:ℝ)*∑i,a i^2) := by
  let q:=meanCurve P x
  have hqpos : 0<‖q‖:=by dsimp[q];linarith only[hr]
  have hm:=contDiff_meanCurve P (fun i=>(hP i).smooth)
  have hd:=(hm.differentiable (by norm_num)).differentiableAt.hasDerivAt (x:=x)
  have hi : ⟪q,deriv (meanCurve P) x⟫_ℝ=
      (1/16:ℝ)*∑i,⟪q-P i x,deriv (P i) x⟫_ℝ := by
    rw[deriv_meanCurve P (fun i=>(hP i).smooth.differentiable (by norm_num)),
      real_inner_smul_right,inner_sum]
    simp_rw[inner_sub_left,unitCurve_orthogonal (hP _),sub_zero]
  have hc:=sum_sq_le_sum_mul_sum_of_sq_le_mul (s:=univ)
    (r:=fun i=>⟪q-P i x,deriv (P i) x⟫_ℝ)
    (f:=fun i=>‖q-P i x‖^2) (g:=fun i=>a i^2)
    (fun _ _=>sq_nonneg _) (fun _ _=>sq_nonneg _) (by
      intro i _
      have h1:=(sq_le_sq₀ (abs_nonneg ⟪q-P i x,deriv (P i) x⟫_ℝ)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
          (abs_real_inner_le_norm (q-P i x) (deriv (P i) x))
      rw[sq_abs,mul_pow] at h1
      have h2:=(sq_le_sq₀ (norm_nonneg _) (hP i).nonneg).mpr (hP i).speed
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)))
  have he:=meanCurve_distance_sq_sum P a x hP
  change (∑i,‖q-P i x‖^2)=_ at he
  rw[he] at hc
  have hsq : ⟪q,deriv (meanCurve P) x⟫_ℝ^2≤
      (1-‖q‖^2)*((1/16:ℝ)*∑i,a i^2) := by
    rw[hi]
    nlinarith only[hc]
  rw[(SU2WilsonAveragedHessian.hasDerivAt_norm hd (norm_pos_iff.mp hqpos)).deriv,div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hqpos)).mpr
  have hq1:=meanCurve_norm_le P a x hP
  have hb : 0≤(1/16:ℝ)*∑i,a i^2:=by positivity
  have hdelta : 0≤1-‖q‖:=by dsimp[q];linarith only[hq1]
  have hquarter : (1/4:ℝ)≤‖q‖^2:=by dsimp[q];nlinarith only[hr,sq_nonneg (‖q‖-1/2)]
  have hsmall : (1-‖q‖^2)≤2*(1-‖q‖):=by nlinarith only[sq_nonneg (1-‖q‖)]
  have h1:=mul_le_mul_of_nonneg_right hsmall hb
  have h2:=mul_le_mul_of_nonneg_left hquarter (mul_nonneg (by positivity : (0:ℝ)≤8*(1-‖q‖)) hb)
  nlinarith only[hsq,h1,h2]


private lemma meanCurve_radial_acceleration (P : PathIndex → ℝ → ℍ) (a : PathIndex → ℝ) (x : ℝ)
    (hP : ∀i,UnitCurveJet (P i) x (a i)) (hr : (1/2:ℝ)≤‖meanCurve P x‖) :
    |deriv (deriv (fun t=>‖meanCurve P t‖)) x|≤3*((1/16:ℝ)*∑i,a i^2) := by
  have hm:=contDiff_meanCurve P (fun i=>(hP i).smooth)
  have hn : meanCurve P x≠0:=norm_pos_iff.mp (by linarith only[hr])
  rw[(hasDerivAt_deriv_norm_general hm hn).deriv]
  have hj:=meanCurve_jet_bounds P a x hP
  have hv:=deriv_norm_sq_le (hm.differentiable (by norm_num)) hn
  have hi:=abs_real_inner_le_norm (meanCurve P x) (deriv (deriv (meanCurve P)) x)
  have hb : 0≤(1/16:ℝ)*∑i,a i^2:=by positivity
  rw[abs_div,abs_norm]
  apply (div_le_iff₀ (norm_pos_iff.mpr hn)).mpr
  calc
    _≤|‖deriv (meanCurve P) x‖^2-(deriv (fun t=>‖meanCurve P t‖) x)^2|+
        |⟪meanCurve P x,deriv (deriv (meanCurve P)) x⟫_ℝ|:=abs_add_le _ _
    _≤((1/16:ℝ)*∑i,a i^2)+‖meanCurve P x‖*((1/16:ℝ)*∑i,a i^2):=by
      rw[abs_of_nonneg (sub_nonneg.mpr hv)]
      have h2:=mul_le_mul_of_nonneg_left hj.2 (norm_nonneg (meanCurve P x))
      nlinarith only[hi,h2,hj.1,sq_nonneg (deriv (fun t=>‖meanCurve P t‖) x)]
    _≤_:=by nlinarith only[mul_le_mul_of_nonneg_right hr hb]

private lemma hasDerivAt_deriv_norm_sq_at {f : ℝ → ℍ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    HasDerivAt (deriv (fun t=>‖f t‖^2))
      (2*(‖deriv f x‖^2+⟪f x,deriv (deriv f) x⟫_ℝ)) x := by
  have hd (t : ℝ) : HasDerivAt f (deriv f t) t:=
    (hf.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hdd:=hf.differentiable_deriv_two.differentiableAt.hasDerivAt (x:=x)
  have he : deriv (fun t=>‖f t‖^2)=(fun t=>2*⟪f t,deriv f t⟫_ℝ) :=
    funext (fun t=>(hd t).norm_sq.deriv)
  rw[he]
  convert! ((hd x).inner ℝ hdd).const_mul 2 using 1 <;> try rfl
  rw[real_inner_self_eq_norm_sq]
  ring

private lemma gaussianRemainder_mean_second_regular (P : PathIndex → ℝ → ℍ)
    (a : PathIndex → ℝ) (x : ℝ) (hP : ∀i,UnitCurveJet (P i) x (a i))
    {s : ℝ} (hs : 0≤s) (hr : (1/2:ℝ)≤‖meanCurve P x‖) :
    |deriv (deriv (fun t=>gaussianRemainder s (meanCurve P t))) x|≤
      (512+16*s*(1-‖meanCurve P x‖))*((1/16:ℝ)*∑i,a i^2) := by
  let f:=meanCurve P
  let r : ℝ → ℝ:=fun t=>‖f t‖
  let b : ℝ:=(1/16:ℝ)*∑i,a i^2
  have hm : ContDiff ℝ 2 f:=contDiff_meanCurve P (fun i=>(hP i).smooth)
  have hn : f x≠0:=norm_pos_iff.mp (by dsimp[f];linarith only[hr])
  have hrc : ContDiffAt ℝ 2 r x:=hm.contDiffAt.norm ℝ hn
  have hj:=meanCurve_jet_bounds P a x hP
  have hd:=meanCurve_radial_speed P a x hP hr
  have ha:=meanCurve_radial_acceleration P a x hP hr
  have hR:=normalizer_curve_second_bound_half hm hs hr
  have hT : HasDerivAt (deriv (fun t=>(3/4:ℝ)*(1-‖f t‖^2)))
      ((-3/2:ℝ)*(‖deriv f x‖^2+⟪f x,deriv (deriv f) x⟫_ℝ)) x := by
    have hq:=hasDerivAt_deriv_norm_sq_at hm x
    have he : deriv (fun t=>(3/4:ℝ)*(1-‖f t‖^2))=(fun t=>(-3/4:ℝ)*deriv (fun t=>‖f t‖^2) t) := by
      funext t
      have h:=(((hasDerivAt_const t (1:ℝ)).sub
        (((hm.norm_sq ℝ).differentiable (by norm_num)).differentiableAt.hasDerivAt)).const_mul (3/4:ℝ)).deriv
      convert! h using 1 <;> try rfl
      ring
    rw[he]
    convert! hq.const_mul (-3/4:ℝ) using 1 <;> try rfl
    ring
  have hdelt : HasDerivAt (deriv (fun t=>(s/2)*(1-r t)^2))
      (s*(deriv r x)^2-s*(1-r x)*deriv (deriv r) x) x := by
    have hdr:=(hrc.differentiableAt (by norm_num)).hasDerivAt
    have hdc : ContDiffAt ℝ 1 (deriv r) x:=hrc.derivWithin (by norm_num)
    have hddr : HasDerivAt (deriv r) (deriv (deriv r) x) x:=
      (hdc.differentiableAt (by norm_num)).hasDerivAt
    have he : deriv (fun t=>(s/2)*(1-r t)^2)=ᶠ[𝓝 x]
        (fun t=>-s*(1-r t)*deriv r t) := by
      filter_upwards[hrc.eventually (by norm_num)] with t ht
      have h:=(((hasDerivAt_const t (1:ℝ)).sub
        ((ht.differentiableAt (by norm_num)).hasDerivAt)).pow 2).const_mul (s/2)
      convert! h.deriv using 1 <;> try rfl
      simp only[Pi.sub_apply,Pi.pow_apply]
      ring
    have h:=(((hasDerivAt_const x (1:ℝ)).sub hdr).const_mul (-s)).mul hddr
    convert! h.congr_of_eventuallyEq he using 1 <;> try rfl
    simp only[Pi.sub_apply]
    ring
  have he : (fun t=>gaussianRemainder s (f t))=(fun t=>radialRemainder s (r t)-
      (3/4:ℝ)*(1-‖f t‖^2)-(s/2)*(1-r t)^2) := by
    funext t
    rw[gaussianRemainder_eq]
    unfold remainder r
    rfl
  have hRD:=(radialRemainder_curve_second hrc s)
  have hcurv:=(hRD.sub hT).sub hdelt
  have hnearT : ∀ᶠt in 𝓝 x,DifferentiableAt ℝ (fun t=>(3/4:ℝ)*(1-‖f t‖^2)) t :=
    Filter.Eventually.of_forall (fun t=>((contDiff_const.mul
      (contDiff_const.sub (hm.norm_sq ℝ))).differentiable (by norm_num)).differentiableAt)
  have hnearR : ∀ᶠt in 𝓝 x,DifferentiableAt ℝ (fun t=>radialRemainder s (r t)) t := by
    filter_upwards[hrc.eventually (by norm_num)] with t ht
    exact ((hasDerivAt_radialRemainder s (r t)).comp t
      ((ht.differentiableAt (by norm_num)).hasDerivAt)).differentiableAt
  have hnearD : ∀ᶠt in 𝓝 x,DifferentiableAt ℝ (fun t=>(s/2)*(1-r t)^2) t := by
    filter_upwards[hrc.eventually (by norm_num)] with t ht
    exact ((hasDerivAt_const t (s/2)).mul
      (((hasDerivAt_const t (1:ℝ)).sub
      ((ht.differentiableAt (by norm_num)).hasDerivAt)).pow 2)).differentiableAt
  have hder : deriv (fun t=>gaussianRemainder s (f t))=ᶠ[𝓝 x]
      (fun t=>deriv (fun t=>radialRemainder s (r t)) t-
        deriv (fun t=>(3/4:ℝ)*(1-‖f t‖^2)) t-
        deriv (fun t=>(s/2)*(1-r t)^2) t) := by
    filter_upwards[hnearR,hnearT,hnearD] with t h1 h2 h3
    rw[he]
    exact (h1.hasDerivAt.sub h2.hasDerivAt |>.sub h3.hasDerivAt).deriv
  rw[(hcurv.congr_of_eventuallyEq hder).deriv]
  have ht : |(-3/2:ℝ)*(‖deriv f x‖^2+⟪f x,deriv (deriv f) x⟫_ℝ)|≤3*b := by
    rw[abs_mul,abs_of_neg (by norm_num : (-3/2:ℝ)<0)]
    have hi:=abs_real_inner_le_norm (f x) (deriv (deriv f) x)
    have hq1:=meanCurve_norm_le P a x hP
    have h2:=(mul_le_mul_of_nonneg_left hj.2 (norm_nonneg (f x)))
    have h3:=(mul_le_mul_of_nonneg_right hq1 (show 0≤b by dsimp[b];positivity))
    have hp : |‖deriv f x‖^2+⟪f x,deriv (deriv f) x⟫_ℝ|≤2*b := by
      apply (abs_add_le _ _).trans
      rw[abs_of_nonneg (sq_nonneg _)]
      dsimp[f,b] at *
      linarith only[hj.1,hi,h2,h3]
    nlinarith only[hp]
  have hdelta : 0≤1-r x:=by dsimp[r,f];linarith only[meanCurve_norm_le P a x hP]
  have hpart : |s*(deriv r x)^2-s*(1-r x)*deriv (deriv r) x|≤11*s*(1-r x)*b := by
    apply (abs_sub _ _).trans
    rw[abs_mul,abs_mul,abs_mul,abs_of_nonneg hs,abs_of_nonneg (sq_nonneg _),abs_of_nonneg hdelta]
    dsimp[r,f,b] at *
    have h1:=mul_le_mul_of_nonneg_left hd hs
    have h2:=mul_le_mul_of_nonneg_left ha (mul_nonneg hs hdelta)
    nlinarith only[h1,h2]
  apply ((abs_sub _ _).trans (add_le_add (abs_sub _ _ ) le_rfl)).trans
  rw[←hRD.deriv]
  have hb0 : 0≤b:=by dsimp[b];positivity
  have hM : |deriv (deriv (fun t=>radialRemainder s (r t))) x|≤432*b := by
    dsimp[f,r,b] at *
    nlinarith only[hR,hj.1,hj.2]
  have hp:=mul_nonneg (mul_nonneg hs hdelta) hb0
  dsimp[f,r,b] at *
  nlinarith only[hM,ht,hpart,hp,hb0]


open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open CompactTransferGap

private def curveZRate (s : ℝ) (q : ℝ → ℍ) (t : ℝ) : ℝ :=
  ∫v : SU2,s*pairing v (deriv q t)*Real.exp (s*pairing v (q t))

private def curveZSecondRate (s : ℝ) (q : ℝ → ℍ) (t : ℝ) : ℝ :=
  ∫v : SU2,(s*pairing v (deriv (deriv q) t)+s^2*(pairing v (deriv q t))^2)*
    Real.exp (s*pairing v (q t))

private lemma hasDerivAt_Z_curve (s : ℝ) (q : ℝ → ℍ) (hq : ContDiff ℝ 2 q) (t : ℝ) :
    HasDerivAt (fun x=>Z s (q x)) (curveZRate s q t) t := by
  have hq0:=hq.continuous
  have hq1:=hq.continuous_deriv (by norm_num)
  have hd (x : ℝ) : HasDerivAt q (deriv q x) x:=
    (hq.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hp (x : ℝ) (v : SU2) : HasDerivAt (fun y=>s*pairing v (q y))
      (s*pairing v (deriv q x)) x := by
    convert! (((hasDerivAt_const x (quaternion v)).inner ℝ (hd x)).const_mul s) using 1 <;> simp[pairing]
  have hi:=Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous
    (volume : Measure SU2) (fun x v=>Real.exp (s*pairing v (q x)))
    (fun x v=>s*pairing v (deriv q x)*Real.exp (s*pairing v (q x)))
    (by unfold pairing;fun_prop) (by unfold pairing;fun_prop)
    (fun x v=>by simpa only[mul_comm] using (hp x v).exp) t
  exact hi

private lemma hasDerivAt_curveZRate (s : ℝ) (q : ℝ → ℍ) (hq : ContDiff ℝ 2 q) (t : ℝ) :
    HasDerivAt (curveZRate s q) (curveZSecondRate s q t) t := by
  have hq0:=hq.continuous
  have hq1:=hq.continuous_deriv (by norm_num)
  have hqder : ContDiff ℝ 1 (deriv q):=hq.deriv'
  have hq2:=hqder.continuous_deriv (by norm_num)
  have hd (x : ℝ) : HasDerivAt q (deriv q x) x:=
    (hq.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hdd (x : ℝ) : HasDerivAt (deriv q) (deriv (deriv q) x) x:=
    hq.differentiable_deriv_two.differentiableAt.hasDerivAt
  have hp (x : ℝ) (v : SU2) : HasDerivAt (fun y=>s*pairing v (q y))
      (s*pairing v (deriv q x)) x := by
    convert! (((hasDerivAt_const x (quaternion v)).inner ℝ (hd x)).const_mul s) using 1 <;> simp[pairing]
  have hp1 (x : ℝ) (v : SU2) : HasDerivAt (fun y=>s*pairing v (deriv q y))
      (s*pairing v (deriv (deriv q) x)) x := by
    convert! (((hasDerivAt_const x (quaternion v)).inner ℝ (hdd x)).const_mul s) using 1 <;> simp[pairing]
  have hi:=Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous
    (volume : Measure SU2) (fun x v=>s*pairing v (deriv q x)*Real.exp (s*pairing v (q x)))
    (fun x v=>(s*pairing v (deriv (deriv q) x)+s^2*(pairing v (deriv q x))^2)*
      Real.exp (s*pairing v (q x)))
    (by unfold pairing;fun_prop) (by unfold pairing;fun_prop)
    (by
      intro x v
      convert! (hp1 x v).mul (hp x v).exp using 1 <;> try rfl
      ring) t
  exact hi

private lemma logZ_curve_second (s : ℝ) (q : ℝ → ℍ) (hq : ContDiff ℝ 2 q) (t : ℝ) :
    deriv (deriv (fun x=>Real.log (Z s (q x)))) t=
      curveZSecondRate s q t/Z s (q t)-(curveZRate s q t/Z s (q t))^2 := by
  have he : deriv (fun x=>Real.log (Z s (q x)))=
      (fun x=>curveZRate s q x/Z s (q x)) :=
    funext (fun x=>((hasDerivAt_Z_curve s q hq x).log (Z_pos s (q x)).ne').deriv)
  rw[he]
  have h : deriv (fun x=>curveZRate s q x/Z s (q x)) t=
      (curveZSecondRate s q t*Z s (q t)-curveZRate s q t*curveZRate s q t)/(Z s (q t))^2 :=
    ((hasDerivAt_curveZRate s q hq t).div
      (hasDerivAt_Z_curve s q hq t) (Z_pos s (q t)).ne').deriv
  rw[h]
  field_simp <;> ring

private lemma curveZRate_bound {s : ℝ} (hs : 0≤s) (q : ℝ → ℍ) (t : ℝ) :
    |curveZRate s q t|≤s*‖deriv q t‖*Z s (q t) := by
  unfold curveZRate
  calc
    _≤∫v : SU2,|s*pairing v (deriv q t)*Real.exp (s*pairing v (q t))|:=
      abs_integral_le_integral_abs
    _≤∫v : SU2,s*‖deriv q t‖*Real.exp (s*pairing v (q t)):=by
      apply integral_mono
        (IntegralKernel.integrable_continuous_fun _ (by unfold pairing;fun_prop))
        (IntegralKernel.integrable_continuous_fun _ (by unfold pairing;fun_prop))
      intro v
      dsimp only
      rw[abs_mul,abs_mul,abs_of_nonneg hs,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_pairing_le v (deriv q t)) hs) (Real.exp_pos _).le
    _=_:=by rw[integral_const_mul];rfl

private lemma curveZSecondRate_bound {s : ℝ} (hs : 0≤s) (q : ℝ → ℍ) (t : ℝ) :
    |curveZSecondRate s q t|≤(s*‖deriv (deriv q) t‖+s^2*‖deriv q t‖^2)*Z s (q t) := by
  unfold curveZSecondRate
  calc
    _≤∫v : SU2,|(s*pairing v (deriv (deriv q) t)+s^2*(pairing v (deriv q t))^2)*
        Real.exp (s*pairing v (q t))|:=abs_integral_le_integral_abs
    _≤∫v : SU2,(s*‖deriv (deriv q) t‖+s^2*‖deriv q t‖^2)*
        Real.exp (s*pairing v (q t)):=by
      apply integral_mono
        (IntegralKernel.integrable_continuous_fun _ (by unfold pairing;fun_prop))
        (IntegralKernel.integrable_continuous_fun _ (by unfold pairing;fun_prop))
      intro v
      dsimp only
      rw[abs_mul,abs_of_pos (Real.exp_pos _)]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply (abs_add_le _ _).trans
      rw[abs_mul,abs_of_nonneg hs,abs_of_nonneg (mul_nonneg (sq_nonneg s) (sq_nonneg _))]
      have h:=abs_pairing_le v (deriv q t)
      have hsq : (pairing v (deriv q t))^2≤‖deriv q t‖^2 := by
        simpa only[sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr h
      exact add_le_add (mul_le_mul_of_nonneg_left (abs_pairing_le _ _) hs)
        (mul_le_mul_of_nonneg_left hsq (sq_nonneg s))
    _=_:=by rw[integral_const_mul];rfl

/-- This estimate differentiates the positive Haar normalizer itself;
no division by the norm of the center is used. -/
private lemma logZ_curve_second_bound {s : ℝ} (hs : 0≤s) (q : ℝ → ℍ)
    (hq : ContDiff ℝ 2 q) (t : ℝ) :
    |deriv (deriv (fun x=>Real.log (Z s (q x)))) t|≤
      2*s^2*‖deriv q t‖^2+s*‖deriv (deriv q) t‖ := by
  rw[logZ_curve_second s q hq t]
  have hz:=Z_pos s (q t)
  have h1:=curveZRate_bound hs q t
  have h2:=curveZSecondRate_bound hs q t
  have hv : |curveZRate s q t/Z s (q t)|≤s*‖deriv q t‖ := by
    rw[abs_div,abs_of_pos hz]
    exact (div_le_iff₀ hz).mpr h1
  have hv2 : (curveZRate s q t/Z s (q t))^2≤s^2*‖deriv q t‖^2 := by
    have h:=(sq_le_sq₀ (abs_nonneg _) (mul_nonneg hs (norm_nonneg _))).mpr hv
    simpa only[sq_abs,mul_pow] using h
  have h2div : |curveZSecondRate s q t/Z s (q t)|≤
      s*‖deriv (deriv q) t‖+s^2*‖deriv q t‖^2 := by
    rw[abs_div,abs_of_pos hz]
    exact (div_le_iff₀ hz).mpr h2
  apply (abs_sub _ _).trans
  rw[abs_of_nonneg (sq_nonneg (curveZRate s q t/Z s (q t)))]
  linarith only[h2div,hv2]



private lemma gaussianRemainder_curve_deriv (s : ℝ) (q : ℝ → ℍ) (hq : ContDiff ℝ 2 q) (t : ℝ) :
    HasDerivAt (fun x=>gaussianRemainder s (q x))
      (curveZRate s q t/Z s (q t)-(s-(3/2:ℝ))*⟪q t,deriv q t⟫_ℝ) t := by
  have hl:=(hasDerivAt_Z_curve s q hq t).log (Z_pos s (q t)).ne'
  have hn:=((hq.differentiable (by norm_num)).differentiableAt.hasDerivAt (x:=t)).norm_sq
  convert! (hl.sub_const (Real.log (Z s 1))).add
    (((hasDerivAt_const t (1:ℝ)).sub hn).const_mul (s/2-(3/4:ℝ))) using 1 <;> try rfl
  ring

private lemma gaussianRemainder_curve_first_bound {s : ℝ} (hs : 0≤s)
    (q : ℝ → ℍ) (hq : ContDiff ℝ 2 q) (t : ℝ) (hr : ‖q t‖≤1) :
    |deriv (fun x=>gaussianRemainder s (q x)) t|≤(2*s+(3/2:ℝ))*‖deriv q t‖ := by
  rw[(gaussianRemainder_curve_deriv s q hq t).deriv]
  have h1:=curveZRate_bound hs q t
  have hz:=Z_pos s (q t)
  have hv : |curveZRate s q t/Z s (q t)|≤s*‖deriv q t‖ := by
    rw[abs_div,abs_of_pos hz]
    exact (div_le_iff₀ hz).mpr h1
  have hc : |s-(3/2:ℝ)|≤s+(3/2:ℝ) := by rw[abs_le];constructor <;> linarith only[hs]
  have hi : |⟪q t,deriv q t⟫_ℝ|≤‖deriv q t‖ := by
    exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hr)
  apply (abs_sub _ _).trans
  rw[abs_mul]
  have hh:=mul_le_mul hc hi (abs_nonneg _) (by positivity : (0:ℝ)≤s+3/2)
  nlinarith only[hv,hh]

private lemma gaussianRemainder_curve_second (s : ℝ) (q : ℝ → ℍ)
    (hq : ContDiff ℝ 2 q) (t : ℝ) :
    deriv (deriv (fun x=>gaussianRemainder s (q x))) t=
      deriv (deriv (fun x=>Real.log (Z s (q x)))) t-
        (s-(3/2:ℝ))*(‖deriv q t‖^2+⟪q t,deriv (deriv q) t⟫_ℝ) := by
  have he : deriv (fun x=>gaussianRemainder s (q x))=
      (fun x=>deriv (fun x=>Real.log (Z s (q x))) x-
        (s-(3/2:ℝ))*⟪q x,deriv q x⟫_ℝ) := by
    funext x
    rw[(gaussianRemainder_curve_deriv s q hq x).deriv,
      ((hasDerivAt_Z_curve s q hq x).log (Z_pos s (q x)).ne').deriv]
  have hlog : ContDiff ℝ 2 (fun x=>Real.log (Z s (q x))) :=
    (SU2WilsonAveragedStein.contDiff_Z_curve s q hq).log (fun x=>(Z_pos s (q x)).ne')
  have h1:=hlog.differentiable_deriv_two.differentiableAt.hasDerivAt (x:=t)
  have h2:=((hq.differentiable (by norm_num)).differentiableAt.hasDerivAt (x:=t)).inner ℝ
    (hq.differentiable_deriv_two.differentiableAt.hasDerivAt (x:=t))
  rw[he]
  have h:= (h1.sub (h2.const_mul (s-(3/2:ℝ)))).deriv
  convert! h using 1 <;> try rfl
  simp only[real_inner_self_eq_norm_sq]
  ring

private lemma gaussianRemainder_mean_second_global (P : PathIndex → ℝ → ℍ)
    (a : PathIndex → ℝ) (x : ℝ) (hP : ∀i,UnitCurveJet (P i) x (a i))
    {s : ℝ} (hs : 0≤s) :
    |deriv (deriv (fun t=>gaussianRemainder s (meanCurve P t))) x|≤
      (2*s^2+3*s+3)*((1/16:ℝ)*∑i,a i^2) := by
  let q:=meanCurve P
  let b : ℝ:=(1/16:ℝ)*∑i,a i^2
  have hq : ContDiff ℝ 2 q:=contDiff_meanCurve P (fun i=>(hP i).smooth)
  have hj:=meanCurve_jet_bounds P a x hP
  have hr:=meanCurve_norm_le P a x hP
  rw[gaussianRemainder_curve_second s q hq x]
  have hl:=logZ_curve_second_bound hs q hq x
  have hi:=abs_real_inner_le_norm (q x) (deriv (deriv q) x)
  have hc : |s-(3/2:ℝ)|≤s+(3/2:ℝ) := by rw[abs_le];constructor <;> linarith only[hs]
  have hb0 : 0≤b:=by dsimp[b];positivity
  have hinner : |⟪q x,deriv (deriv q) x⟫_ℝ|≤b := by
    have h1:=mul_le_mul_of_nonneg_left hj.2 (norm_nonneg (q x))
    have h2:=mul_le_mul_of_nonneg_right hr hb0
    dsimp[q,b] at *
    linarith only[hi,h1,h2]
  have hnorm : |‖deriv q x‖^2+⟪q x,deriv (deriv q) x⟫_ℝ|≤2*b := by
    apply (abs_add_le _ _).trans
    rw[abs_of_nonneg (sq_nonneg _)]
    dsimp[q,b] at *
    linarith only[hj.1,hinner]
  apply (abs_sub _ _).trans
  rw[abs_mul]
  have hm:=mul_le_mul hc hnorm (abs_nonneg _) (by positivity : (0:ℝ)≤s+3/2)
  have h1:=mul_le_mul_of_nonneg_left hj.1 (by positivity : (0:ℝ)≤2*s^2)
  have h2:=mul_le_mul_of_nonneg_left hj.2 hs
  dsimp[q,b] at *
  nlinarith only[hl,hm,h1,h2]


private lemma gaussianRemainder_mean_radial_deriv (P : PathIndex → ℝ → ℍ)
    (a : PathIndex → ℝ) (x : ℝ) (hP : ∀i,UnitCurveJet (P i) x (a i))
    (s : ℝ) (hr : (1/2:ℝ)≤‖meanCurve P x‖) :
    HasDerivAt (fun t=>gaussianRemainder s (meanCurve P t))
      ((deriv (radialRemainder s) ‖meanCurve P x‖+(3/2:ℝ)*‖meanCurve P x‖+
        s*(1-‖meanCurve P x‖))*deriv (fun t=>‖meanCurve P t‖) x) x := by
  let r : ℝ → ℝ:=fun t=>‖meanCurve P t‖
  have hm:=contDiff_meanCurve P (fun i=>(hP i).smooth)
  have hn : meanCurve P x≠0:=norm_pos_iff.mp (by linarith only[hr])
  have hdr : HasDerivAt r (deriv r x) x:=
    ((hm.contDiffAt.norm ℝ hn).differentiableAt (by norm_num)).hasDerivAt
  have hR:=((hasDerivAt_radialRemainder s (r x)).comp x hdr)
  rw[←(hasDerivAt_radialRemainder s (r x)).deriv] at hR
  have hT:=(((hasDerivAt_const x (1:ℝ)).sub (hdr.pow 2)).const_mul (3/4:ℝ))
  have hD:=(((hasDerivAt_const x (1:ℝ)).sub hdr).pow 2).const_mul (s/2)
  have he : (fun t=>gaussianRemainder s (meanCurve P t))=
      (fun t=>radialRemainder s (r t)-(3/4:ℝ)*(1-(r t)^2)-(s/2)*(1-r t)^2) := by
    funext t
    rw[gaussianRemainder_eq]
    unfold remainder r
    rfl
  rw[he]
  convert! (hR.sub hT).sub hD using 1 <;> try rfl
  simp only[Pi.sub_apply]
  dsimp[r]
  ring

private lemma gaussianRemainder_mean_first_regular (P : PathIndex → ℝ → ℍ)
    (a : PathIndex → ℝ) (x : ℝ) (hP : ∀i,UnitCurveJet (P i) x (a i))
    {s : ℝ} (hs : 0≤s) (hr : (1/2:ℝ)≤‖meanCurve P x‖) :
    (deriv (fun t=>gaussianRemainder s (meanCurve P t)) x)^2≤
      8*(1-‖meanCurve P x‖)*(18+s*(1-‖meanCurve P x‖))^2*((1/16:ℝ)*∑i,a i^2) := by
  have hd:=meanCurve_radial_speed P a x hP hr
  have hr1:=meanCurve_norm_le P a x hP
  have hδ : 0≤1-‖meanCurve P x‖:=sub_nonneg.mpr hr1
  rw[(gaussianRemainder_mean_radial_deriv P a x hP s hr).deriv,mul_pow]
  have hc : |deriv (radialRemainder s) ‖meanCurve P x‖+(3/2:ℝ)*‖meanCurve P x‖+
      s*(1-‖meanCurve P x‖)|≤18+s*(1-‖meanCurve P x‖) := by
    have hR:=radialRemainder_deriv_abs_le hs (by linarith only[hr] : 0<‖meanCurve P x‖)
    have hR16 : |deriv (radialRemainder s) ‖meanCurve P x‖|≤16 :=
      hR.trans ((div_le_iff₀ (show 0<‖meanCurve P x‖ by linarith only[hr])).mpr (by linarith only[hr]))
    calc
      _≤(|deriv (radialRemainder s) ‖meanCurve P x‖|+
          |(3/2:ℝ)*‖meanCurve P x‖|)+|s*(1-‖meanCurve P x‖)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _≤_:=by
        rw[abs_of_nonneg (by positivity : (0:ℝ)≤(3/2:ℝ)*‖meanCurve P x‖),
          abs_of_nonneg (mul_nonneg hs hδ)]
        nlinarith only[hR16,hr1]
  have hq : (deriv (radialRemainder s) ‖meanCurve P x‖+(3/2:ℝ)*‖meanCurve P x‖+
      s*(1-‖meanCurve P x‖))^2≤(18+s*(1-‖meanCurve P x‖))^2 := by
    simpa only[sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) (by positivity : (0:ℝ)≤18+s*(1-‖meanCurve P x‖))).mpr hc
  calc
    _≤(18+s*(1-‖meanCurve P x‖))^2*(deriv (fun t=>‖meanCurve P t‖) x)^2:=
      mul_le_mul_of_nonneg_right hq (sq_nonneg _)
    _≤(18+s*(1-‖meanCurve P x‖))^2*(8*(1-‖meanCurve P x‖)*((1/16:ℝ)*∑i,a i^2)):=
      mul_le_mul_of_nonneg_left hd (sq_nonneg _)
    _=_:=by ring


private lemma pow_mul_exp_neg_le {c x : ℝ} (hc : 0<c) (hx : 0≤x) (n : ℕ) :
    x^n*Real.exp (-c*x)≤(n.factorial:ℝ)/c^n := by
  have hf : 0<(n.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos n
  have h:=Real.pow_div_factorial_le_exp (c*x) (mul_nonneg hc.le hx) n
  have h1:=(div_le_iff₀ hf).mp h
  have h2:=mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-c*x)).le
  have he : Real.exp (c*x)*Real.exp (-c*x)=1 := by
    rw[←Real.exp_add]
    have hz : c*x+-c*x=0:=by ring
    rw[hz,Real.exp_zero]
  have hright : Real.exp (c*x)*(n.factorial:ℝ)*Real.exp (-c*x)=(n.factorial:ℝ) := by
    calc
      _=(n.factorial:ℝ)*(Real.exp (c*x)*Real.exp (-c*x)):=by ring
      _=_:=by rw[he,mul_one]
  rw[hright] at h2
  apply (le_div_iff₀ (pow_pos hc n)).mpr
  calc
    _=(c*x)^n*Real.exp (-c*x):=by rw[mul_pow];ring
    _≤_:=h2

private lemma badRegion_pow_exp {a β A : ℝ} (ha : 0<a) (hβ : 0≤β)
    (hA : (1/512:ℝ)≤A) (n : ℕ) :
    β^n*Real.exp (-a*β*A)≤(n.factorial:ℝ)*(512/a)^n := by
  have he : Real.exp (-a*β*A)≤Real.exp (-(a/512)*β) := by
    apply Real.exp_le_exp.mpr
    have h:=mul_le_mul_of_nonneg_left hA (mul_nonneg ha.le hβ)
    nlinarith only[h]
  have h:=mul_le_mul_of_nonneg_left he (pow_nonneg hβ n)
  apply h.trans
  have hh:=pow_mul_exp_neg_le (show 0<a/512 by positivity) hβ n
  exact hh.trans_eq (by rw[div_eq_mul_inv,←inv_pow,inv_div])



/-- Uniform constant for the local second response. -/
def secondRegulatorConstant (a : ℝ) : ℝ := 512+32768/a+134217728/a^2

private lemma gaussianRemainder_mean_second_regulated (P : PathIndex → ℝ → ℍ)
    (a : PathIndex → ℝ) (x : ℝ) (hP : ∀i,UnitCurveJet (P i) x (a i))
    {β s c A : ℝ} (hβ : 1≤β) (hs : 0≤s) (hsβ : s≤8*β)
    (hc : 0<c) (hA : 0≤A) (hδ : 1-‖meanCurve P x‖≤256*A) :
    Real.exp (-c*β*A)*|deriv (deriv (fun t=>gaussianRemainder s (meanCurve P t))) x|≤
      secondRegulatorConstant c*((1/16:ℝ)*∑i,a i^2) := by
  let w : ℝ:=Real.exp (-c*β*A)
  let b : ℝ:=(1/16:ℝ)*∑i,a i^2
  have hβp : 0<β:=by linarith only[hβ]
  have hw : 0≤w:=(Real.exp_pos _).le
  have hw1 : w≤1:=Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith only[hc]) hβp.le) hA)
  have hb : 0≤b:=by dsimp[b];positivity
  have hnorm:=meanCurve_norm_le P a x hP
  have hδ0 : 0≤1-‖meanCurve P x‖:=sub_nonneg.mpr hnorm
  change w*|deriv (deriv (fun t=>gaussianRemainder s (meanCurve P t))) x|≤secondRegulatorConstant c*b
  by_cases hg : (1/2:ℝ)≤‖meanCurve P x‖
  · have h:=gaussianRemainder_mean_second_regular P a x hP hs hg
    change |deriv (deriv (fun t=>gaussianRemainder s (meanCurve P t))) x|≤
      (512+16*s*(1-‖meanCurve P x‖))*b at h
    have hp:=pow_mul_exp_neg_le (mul_pos hc hβp) hA 1
    norm_num only[pow_one,Nat.factorial_one,Nat.cast_one] at hp
    have he : Real.exp (-(c*β)*A)=w:=by dsimp[w];congr 1;ring
    rw[he] at hp
    have hβmul:=mul_le_mul_of_nonneg_left hp hβp.le
    have hrhs : β*(1/(c*β))=1/c:=by field_simp
    rw[hrhs] at hβmul
    have hprod : s*(1-‖meanCurve P x‖)≤(8*β)*(256*A):=
      mul_le_mul hsβ hδ hδ0 (by positivity)
    have hm:=mul_le_mul_of_nonneg_right hprod hw
    have hlarge : 16*s*(1-‖meanCurve P x‖)*w≤32768/c := by
      calc
        _=16*(s*(1-‖meanCurve P x‖)*w):=by ring
        _≤16*((8*β)*(256*A)*w):=mul_le_mul_of_nonneg_left hm (by norm_num)
        _=32768*(β*(A*w)):=by ring
        _≤32768*(1/c):=mul_le_mul_of_nonneg_left hβmul (by norm_num)
        _=32768/c:=by ring
    have hsmall : 512*w≤512:=by linarith only[hw1]
    have hcoef : w*(512+16*s*(1-‖meanCurve P x‖))≤512+32768/c := by
      nlinarith only[hlarge,hsmall]
    calc
      _≤w*((512+16*s*(1-‖meanCurve P x‖))*b):=mul_le_mul_of_nonneg_left h hw
      _=(w*(512+16*s*(1-‖meanCurve P x‖)))*b:=by ring
      _≤(512+32768/c)*b:=mul_le_mul_of_nonneg_right hcoef hb
      _≤_:=by
        unfold secondRegulatorConstant
        have he : 0≤(134217728/c^2)*b:=by positivity
        nlinarith only[he]
  · have hbad : (1/512:ℝ)≤A:=by nlinarith only[hδ,lt_of_not_ge hg]
    have h:=gaussianRemainder_mean_second_global P a x hP hs
    change |deriv (deriv (fun t=>gaussianRemainder s (meanCurve P t))) x|≤
      (2*s^2+3*s+3)*b at h
    have hs2 : s^2≤64*β^2 := by
      have hh:=(sq_le_sq₀ hs (by positivity : (0:ℝ)≤8*β)).mpr hsβ
      nlinarith only[hh]
    have hβsq : β≤β^2:=by nlinarith only[mul_nonneg hβp.le (sub_nonneg.mpr hβ)]
    have hβsq1 : 1≤β^2:=hβ.trans hβsq
    have hcoef : 2*s^2+3*s+3≤256*β^2:=by nlinarith only[hs2,hsβ,hβsq,hβsq1]
    have hp:=badRegion_pow_exp hc hβp.le hbad 2
    norm_num only[Nat.factorial_succ,Nat.factorial_zero,Nat.cast_ofNat,Nat.cast_mul,mul_one] at hp
    have hp' : β^2*w≤524288/c^2 := by
      exact hp.trans_eq (by field_simp;ring)
    have hcw : (2*s^2+3*s+3)*w≤134217728/c^2 := by
      calc
        _≤(256*β^2)*w:=mul_le_mul_of_nonneg_right hcoef hw
        _=256*(β^2*w):=by ring
        _≤256*(524288/c^2):=mul_le_mul_of_nonneg_left hp' (by norm_num)
        _=134217728/c^2:=by ring
    calc
      _≤w*((2*s^2+3*s+3)*b):=mul_le_mul_of_nonneg_left h hw
      _=((2*s^2+3*s+3)*w)*b:=by ring
      _≤(134217728/c^2)*b:=mul_le_mul_of_nonneg_right hcw hb
      _≤_:=by
        unfold secondRegulatorConstant
        have he : 0≤(512+32768/c)*b:=by positivity
        nlinarith only[he]


private lemma defect_pow_exp {c β A δ : ℝ} (hc : 0<c) (hβ : 0<β) (hA : 0≤A)
    (hδ0 : 0≤δ) (hδ : δ≤256*A) (n : ℕ) :
    (β*δ)^n*Real.exp (-c*β*A)≤(n.factorial:ℝ)*(256/c)^n := by
  have hpow:=pow_le_pow_left₀ (mul_nonneg hβ.le hδ0)
    (mul_le_mul_of_nonneg_left hδ hβ.le) n
  have hp:=pow_mul_exp_neg_le hc (mul_nonneg hβ.le hA) n
  have he : Real.exp (-c*(β*A))=Real.exp (-c*β*A):=by congr 1;ring
  rw[he] at hp
  calc
    _≤(β*(256*A))^n*Real.exp (-c*β*A):=
      mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _=256^n*((β*A)^n*Real.exp (-c*β*A)):=by simp only[mul_pow];ring
    _≤256^n*((n.factorial:ℝ)/c^n):=mul_le_mul_of_nonneg_left hp (by positivity)
    _=(n.factorial:ℝ)*(256/c)^n:=by rw[div_pow];ring

private lemma kernelCorrection_linear {s : ℝ} (hs : 0≤s) : kernelCorrection s≤18+16*s := by
  have h:=kernelCorrection_le_sqrt hs
  have hr : Real.sqrt s≤s+1 := by nlinarith only[hs,sq_nonneg (Real.sqrt s-1),Real.sq_sqrt hs]
  nlinarith only[h,hr]

private lemma gaussianRemainder_value_global {s : ℝ} (hs : 0≤s) (q : ℍ) (hq : ‖q‖≤1) :
    |gaussianRemainder s q|≤kernelCorrection s+(3/4:ℝ)+s/2 := by
  have hR0:=radialRemainder_nonneg hs hq
  have hZ:=log_Z_le hs q
  have hR : radialRemainder s ‖q‖≤kernelCorrection s := by
    unfold radialRemainder radialZ kernelCorrection
    rw[←Z_eq_radial s q]
    simp only[one_smul]
    linarith only[hZ]
  have hT : 0≤(3/4:ℝ)*(1-‖q‖^2) := by nlinarith only[hq,mul_nonneg (norm_nonneg q) (sub_nonneg.mpr hq)]
  have hD : 0≤(s/2)*(1-‖q‖)^2:=by positivity
  rw[gaussianRemainder_eq]
  unfold remainder
  apply ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans
  rw[abs_of_nonneg hR0,abs_of_nonneg hT,abs_of_nonneg hD]
  have hsq : (1-‖q‖)^2≤1:=by nlinarith only[norm_nonneg q,hq,mul_nonneg (norm_nonneg q) (sub_nonneg.mpr hq)]
  have h1:=mul_le_mul_of_nonneg_left hsq (div_nonneg hs (by norm_num : (0:ℝ)≤2))
  nlinarith only[hR,h1,sq_nonneg ‖q‖]

private lemma gaussianRemainder_value_regular {s : ℝ} (hs : 0≤s) (q : ℍ)
    (hq0 : (1/2:ℝ)≤‖q‖) (hq : ‖q‖≤1) :
    |gaussianRemainder s q|≤18*(1-‖q‖)+(s/2)*(1-‖q‖)^2 := by
  have hR0:=radialRemainder_nonneg hs hq
  have hR:=radialRemainder_le hs hq0 hq
  have hT : 0≤(3/4:ℝ)*(1-‖q‖^2) := by nlinarith only[hq,mul_nonneg (norm_nonneg q) (sub_nonneg.mpr hq)]
  have hD : 0≤(s/2)*(1-‖q‖)^2:=by positivity
  rw[gaussianRemainder_eq]
  unfold remainder
  apply ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans
  rw[abs_of_nonneg hR0,abs_of_nonneg hT,abs_of_nonneg hD]
  have ht : (3/4:ℝ)*(1-‖q‖^2)≤(3/2:ℝ)*(1-‖q‖):=by nlinarith only[sq_nonneg (1-‖q‖)]
  have hδ:=sub_nonneg.mpr hq
  linarith only[hR,ht,hδ]

/-- Uniform constant for the local value. -/
def valueRegulatorConstant (c : ℝ) : ℝ := 4608/c+134742016/c^2

private lemma gaussianRemainder_value_regulated {β s c A : ℝ} (hβ : 1≤β)
    (hs : 0≤s) (hsβ : s≤8*β) (hc : 0<c) (hA : 0≤A)
    (q : ℍ) (hq : ‖q‖≤1) (hδ : 1-‖q‖≤256*A) :
    β*Real.exp (-c*β*A)*|gaussianRemainder s q|≤valueRegulatorConstant c := by
  let w : ℝ:=Real.exp (-c*β*A)
  let δ : ℝ:=1-‖q‖
  have hw : 0≤w:=(Real.exp_pos _).le
  have hβp : 0<β:=by linarith only[hβ]
  have hδ0 : 0≤δ:=sub_nonneg.mpr hq
  change β*w*|gaussianRemainder s q|≤valueRegulatorConstant c
  by_cases hg : (1/2:ℝ)≤‖q‖
  · have h:=gaussianRemainder_value_regular hs q hg hq
    change |gaussianRemainder s q|≤18*δ+(s/2)*δ^2 at h
    have h1:=defect_pow_exp hc hβp hA hδ0 hδ 1
    have h2:=defect_pow_exp hc hβp hA hδ0 hδ 2
    norm_num only[Nat.factorial_succ,Nat.factorial_zero,Nat.cast_ofNat,Nat.cast_mul,mul_one,one_mul,pow_one] at h1 h2
    change (β*δ)*w≤256/c at h1
    have h2' : (β*δ)^2*w≤131072/c^2 :=
      h2.trans_eq (by field_simp;ring)
    have hwidth : s/2≤4*β:=by linarith only[hsβ]
    have hwidth':=(mul_le_mul_of_nonneg_right hwidth (sq_nonneg δ))
    have hbound : |gaussianRemainder s q|≤18*δ+4*β*δ^2 := by linarith only[h,hwidth']
    calc
      _≤β*w*(18*δ+4*β*δ^2):=mul_le_mul_of_nonneg_left hbound (mul_nonneg hβp.le hw)
      _=18*((β*δ)*w)+4*((β*δ)^2*w):=by ring
      _≤18*(256/c)+4*(131072/c^2):=add_le_add
        (mul_le_mul_of_nonneg_left h1 (by norm_num)) (mul_le_mul_of_nonneg_left h2' (by norm_num))
      _=4608/c+524288/c^2:=by ring
      _≤_:=by
        unfold valueRegulatorConstant
        exact add_le_add le_rfl
          (div_le_div_of_nonneg_right (by norm_num : (524288:ℝ)≤134742016) (sq_nonneg c))
  · have hbad : (1/512:ℝ)≤A:=by nlinarith only[hδ,lt_of_not_ge hg]
    have h:=gaussianRemainder_value_global hs q hq
    have hk:=kernelCorrection_linear hs
    have hraw : |gaussianRemainder s q|≤256*β := by nlinarith only[h,hk,hsβ,hβ]
    have hp:=badRegion_pow_exp hc hβp.le hbad 2
    norm_num only[Nat.factorial_succ,Nat.factorial_zero,Nat.cast_ofNat,Nat.cast_mul,mul_one] at hp
    have hp' : β^2*w≤524288/c^2:=hp.trans_eq (by field_simp;ring)
    calc
      _≤β*w*(256*β):=mul_le_mul_of_nonneg_left hraw (mul_nonneg hβp.le hw)
      _=256*(β^2*w):=by ring
      _≤256*(524288/c^2):=mul_le_mul_of_nonneg_left hp' (by norm_num)
      _=134217728/c^2:=by ring
      _≤_:=by
        unfold valueRegulatorConstant
        exact (div_le_div_of_nonneg_right (by norm_num : (134217728:ℝ)≤134742016) (sq_nonneg c)).trans
          (le_add_of_nonneg_left (by positivity))


/-- Uniform constant for the square of the local first response. -/
def firstRegulatorConstant (c : ℝ) : ℝ :=
  331776/c+75497472/c^2+39057358848/c^3

private lemma gaussianRemainder_mean_first_regulated (P : PathIndex → ℝ → ℍ)
    (a : PathIndex → ℝ) (x : ℝ) (hP : ∀i,UnitCurveJet (P i) x (a i))
    {β s c A : ℝ} (hβ : 1≤β) (hs : 0≤s) (hsβ : s≤8*β)
    (hc : 0<c) (hA : 0≤A) (hδ : 1-‖meanCurve P x‖≤256*A) :
    β*Real.exp (-(2*c)*β*A)*(deriv (fun t=>gaussianRemainder s (meanCurve P t)) x)^2≤
      firstRegulatorConstant c*((1/16:ℝ)*∑i,a i^2) := by
  let w : ℝ:=Real.exp (-(2*c)*β*A)
  let b : ℝ:=(1/16:ℝ)*∑i,a i^2
  let δ : ℝ:=1-‖meanCurve P x‖
  have hβp : 0<β:=by linarith only[hβ]
  have hw : 0≤w:=(Real.exp_pos _).le
  have hb : 0≤b:=by dsimp[b];positivity
  have hnorm:=meanCurve_norm_le P a x hP
  have hδ0 : 0≤δ:=sub_nonneg.mpr hnorm
  change β*w*(deriv (fun t=>gaussianRemainder s (meanCurve P t)) x)^2≤firstRegulatorConstant c*b
  by_cases hg : (1/2:ℝ)≤‖meanCurve P x‖
  · have h:=gaussianRemainder_mean_first_regular P a x hP hs hg
    change (deriv (fun t=>gaussianRemainder s (meanCurve P t)) x)^2≤8*δ*(18+s*δ)^2*b at h
    have h1:=defect_pow_exp (by positivity : 0<2*c) hβp hA hδ0 hδ 1
    have h2:=defect_pow_exp (by positivity : 0<2*c) hβp hA hδ0 hδ 2
    have h3:=defect_pow_exp (by positivity : 0<2*c) hβp hA hδ0 hδ 3
    norm_num only[Nat.factorial_succ,Nat.factorial_zero,Nat.cast_ofNat,Nat.cast_mul,mul_one,one_mul,pow_one] at h1 h2 h3
    have h1' : (β*δ)*w≤128/c:=h1.trans_eq (by field_simp;ring)
    have h2' : (β*δ)^2*w≤32768/c^2:=h2.trans_eq (by field_simp;ring)
    have h3' : (β*δ)^3*w≤12582912/c^3:=h3.trans_eq (by field_simp;ring)
    have ht : 18+s*δ≤18+8*β*δ:=by
      have hh:=mul_le_mul_of_nonneg_right hsβ hδ0
      linarith only[hh]
    have hsq : (18+s*δ)^2≤(18+8*β*δ)^2:=
      (sq_le_sq₀ (by positivity) (by positivity)).mpr ht
    have hpoly : 8*δ*(18+s*δ)^2*b≤8*δ*(18+8*β*δ)^2*b :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) hb
    have hmoment : 2592*((β*δ)*w)+2304*((β*δ)^2*w)+512*((β*δ)^3*w)≤
        2592*(128/c)+2304*(32768/c^2)+512*(12582912/c^3) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1' (by norm_num))
        (mul_le_mul_of_nonneg_left h2' (by norm_num)))
        (mul_le_mul_of_nonneg_left h3' (by norm_num))
    calc
      _≤β*w*(8*δ*(18+s*δ)^2*b):=mul_le_mul_of_nonneg_left h (mul_nonneg hβp.le hw)
      _≤β*w*(8*δ*(18+8*β*δ)^2*b):=mul_le_mul_of_nonneg_left hpoly (mul_nonneg hβp.le hw)
      _=(2592*((β*δ)*w)+2304*((β*δ)^2*w)+512*((β*δ)^3*w))*b:=by ring
      _≤(2592*(128/c)+2304*(32768/c^2)+512*(12582912/c^3))*b:=
        mul_le_mul_of_nonneg_right hmoment hb
      _=(331776/c+75497472/c^2+6442450944/c^3)*b:=by ring
      _≤_:=by
        apply mul_le_mul_of_nonneg_right _ hb
        unfold firstRegulatorConstant
        exact add_le_add le_rfl
          (div_le_div_of_nonneg_right (by norm_num : (6442450944:ℝ)≤39057358848) (pow_nonneg hc.le 3))
  · have hbad : (1/512:ℝ)≤A:=by nlinarith only[hδ,lt_of_not_ge hg]
    let q:=meanCurve P
    have hq : ContDiff ℝ 2 q:=contDiff_meanCurve P (fun i=>(hP i).smooth)
    have h:=gaussianRemainder_curve_first_bound hs q hq x hnorm
    have hj:=meanCurve_jet_bounds P a x hP
    have hsq0 : (deriv (fun t=>gaussianRemainder s (meanCurve P t)) x)^2≤
        (2*s+(3/2:ℝ))^2*‖deriv q x‖^2 := by
      have hh:=(sq_le_sq₀ (abs_nonneg _) (by positivity : (0:ℝ)≤(2*s+3/2)*‖deriv q x‖)).mpr h
      simpa only[sq_abs,mul_pow] using hh
    have hc18 : 2*s+(3/2:ℝ)≤18*β:=by linarith only[hsβ,hβ]
    have hc2 : (2*s+(3/2:ℝ))^2≤324*β^2 := by
      have hh:=(sq_le_sq₀ (by positivity : (0:ℝ)≤2*s+3/2) (by positivity)).mpr hc18
      nlinarith only[hh]
    have hraw : (deriv (fun t=>gaussianRemainder s (meanCurve P t)) x)^2≤324*β^2*b := by
      exact hsq0.trans ((mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hj.1 (by positivity)))
    have hp:=badRegion_pow_exp (by positivity : 0<2*c) hβp.le hbad 3
    norm_num only[Nat.factorial_succ,Nat.factorial_zero,Nat.cast_ofNat,Nat.cast_mul,mul_one] at hp
    have hp' : β^3*w≤100663296/c^3:=hp.trans_eq (by field_simp;ring)
    calc
      _≤β*w*(324*β^2*b):=mul_le_mul_of_nonneg_left hraw (mul_nonneg hβp.le hw)
      _=324*(β^3*w)*b:=by ring
      _≤324*(100663296/c^3)*b:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp' (by norm_num)) hb
      _=(32614907904/c^3)*b:=by ring
      _≤_:=by
        apply mul_le_mul_of_nonneg_right _ hb
        unfold firstRegulatorConstant
        exact (div_le_div_of_nonneg_right (by norm_num : (32614907904:ℝ)≤39057358848) (pow_nonneg hc.le 3)).trans
          (le_add_of_nonneg_left (by positivity))


open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedBlock
open SU2WilsonAveragedFiniteEnergy MaxwellAveragedBlock

/-- The existing Wilson regulator on the exact curvature neighborhood of
the implementing ordered paths. -/
abbrev regulator (n : ℕ) (c β : ℝ) (l : Link 4 n) : C(Field (doubleIndex n),ℝ) :=
  WilsonGaugeAverage.wilsonRegulator (doubleIndex n) (meanCurvatureNeighborhood l) (c*β)

lemma regulator_apply {n : ℕ} (c β : ℝ) (l : Link 4 n) (U : Field (doubleIndex n)) :
    regulator n c β l U=Real.exp (c*β*neighborhoodAction U l) := by
  have h : (∑ p ∈ meanCurvatureNeighborhood l,
      SU2WilsonAssembly.ScaleTwo.plaquetteAction p U) = neighborhoodAction U l :=
    Finset.sum_congr rfl fun p _ => SU2WilsonAssembly.ScaleTwo.plaquetteAction_apply p U
  exact congrArg (fun y : ℝ => Real.exp (c*β*y)) h

lemma regulator_inverse {n : ℕ} (c β : ℝ) (l : Link 4 n) (U : Field (doubleIndex n)) :
    (regulator n c β l U)⁻¹=Real.exp (-c*β*neighborhoodAction U l) := by
  rw[regulator_apply,←Real.exp_neg]
  congr 1
  ring

lemma regulator_inverse_sq {n : ℕ} (c β : ℝ) (l : Link 4 n) (U : Field (doubleIndex n)) :
    ((regulator n c β l U)⁻¹)^2=Real.exp (-(2*c)*β*neighborhoodAction U l) := by
  rw[regulator_inverse,pow_two,←Real.exp_add]
  congr 1
  ring

/-- The local quadratic source budget counts the two path links and every
ordered connector at both endpoints. -/
def responseBudget {n : ℕ} (A : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) : ℝ :=
  (1/16:ℝ)*∑i : PathIndex,(pathBudget (fun e=>‖A e‖) l i)^2

lemma responseBudget_nonneg {n : ℕ} (A : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) :
    0≤responseBudget A l := by unfold responseBudget;positivity

/-- Summing the local source budgets costs at most 129, independently of
the torus volume. -/
lemma sum_responseBudget_le {n : ℕ} (A : Link 4 (doubleIndex n) → Vector) :
    (∑l : Link 4 n,responseBudget A l)≤129*∑e,‖A e‖^2 := by
  unfold responseBudget
  rw[←mul_sum]
  have h:=mul_le_mul_of_nonneg_left (sum_pathBudget_sq_le (fun e=>‖A e‖))
    (by norm_num : (0:ℝ)≤1/16)
  unfold MaxwellAveragedGap.mass at h
  exact h.trans (by nlinarith only[sum_nonneg (fun e (_ : e∈(univ : Finset (Link 4 (doubleIndex n))))=>sq_nonneg ‖A e‖)])

/-- Full-field inverse-coupling value bound for the actual smooth kernel
remainder. All constants are chosen before the volume and field. -/
lemma actual_value_regulated {β s c : ℝ} (hβ : 1≤β) (hs : 0≤s) (hsβ : s≤8*β)
    (hc : 0<c) {n : ℕ} (U : Field (doubleIndex n)) (l : Link 4 n) :
    β*(regulator n c β l U)⁻¹*|gaussianRemainder s (mean U l)|≤valueRegulatorConstant c := by
  rw[regulator_inverse]
  exact gaussianRemainder_value_regulated hβ hs hsβ hc (neighborhoodAction_nonneg U l)
    (mean U l) (norm_mean_le U l) (normDefect_local U l)

/-- The regulated first response is `O(beta^(-1/2))` in the local source
seminorm. The theorem keeps its square, with every path contact included. -/
lemma actual_first_regulated {β s c : ℝ} (hβ : 1≤β) (hs : 0≤s) (hsβ : s≤8*β)
    (hc : 0<c) {n : ℕ} (U : Field (doubleIndex n))
    (A : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) :
    β*((regulator n c β l U)⁻¹*deriv
      (fun t=>gaussianRemainder s (mean (fun e=>linkGeodesic (U e) (A e) t) l)) 0)^2≤
      firstRegulatorConstant c*responseBudget A l := by
  rw[mul_pow,regulator_inverse_sq]
  let V (t : ℝ) (e : Link 4 (doubleIndex n)):=linkGeodesic (U e) (A e) t
  let P (i : PathIndex) (t : ℝ):=quaternion (path (V t) l i)
  have hP (i : PathIndex):=unitCurveJet_path V (fun e=>‖A e‖) 0
    (fun e=>unitCurveJet_linkGeodesic (U e) (A e) 0) l i
  have hzero : V 0=U := by funext e;simp[V,linkGeodesic]
  have hmean : meanCurve P 0=mean U l:=by change mean (V 0) l=_;rw[hzero]
  have h:=gaussianRemainder_mean_first_regulated P (fun i=>pathBudget (fun e=>‖A e‖) l i) 0 hP
    hβ hs hsβ hc (neighborhoodAction_nonneg U l) (by rw[hmean];exact normDefect_local U l)
  simpa only[responseBudget,meanCurve,mean,P,V,mul_assoc] using h

/-- A genuine geodesic second response at every fine field, including
vanishing path means. The unscaled second response is bounded, not asserted
to be inverse-coupling small. -/
lemma actual_second_regulated {β s c : ℝ} (hβ : 1≤β) (hs : 0≤s) (hsβ : s≤8*β)
    (hc : 0<c) {n : ℕ} (U : Field (doubleIndex n))
    (A : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) :
    (regulator n c β l U)⁻¹*|deriv (deriv
      (fun t=>gaussianRemainder s (mean (fun e=>linkGeodesic (U e) (A e) t) l))) 0|≤
      secondRegulatorConstant c*responseBudget A l := by
  rw[regulator_inverse]
  let V (t : ℝ) (e : Link 4 (doubleIndex n)):=linkGeodesic (U e) (A e) t
  let P (i : PathIndex) (t : ℝ):=quaternion (path (V t) l i)
  have hP (i : PathIndex):=unitCurveJet_path V (fun e=>‖A e‖) 0
    (fun e=>unitCurveJet_linkGeodesic (U e) (A e) 0) l i
  have hzero : V 0=U := by funext e;simp[V,linkGeodesic]
  have hmean : meanCurve P 0=mean U l:=by change mean (V 0) l=_;rw[hzero]
  have h:=gaussianRemainder_mean_second_regulated P (fun i=>pathBudget (fun e=>‖A e‖) l i) 0 hP
    hβ hs hsβ hc (neighborhoodAction_nonneg U l) (by rw[hmean];exact normDefect_local U l)
  simpa only[responseBudget,meanCurve,mean,P,V,mul_assoc] using h

lemma regulator_gauge {n : ℕ} (c β : ℝ) (g : Site 4 (doubleIndex n) → SU2)
    (U : Field (doubleIndex n)) (l : Link 4 n) :
    regulator n c β l (gaugeAct g U)=regulator n c β l U :=
  WilsonGaugeAverage.wilsonRegulator_gauge _ _ _ g U

lemma actual_remainder_gauge {n : ℕ} (s : ℝ) (g : Site 4 (doubleIndex n) → SU2)
    (U : Field (doubleIndex n)) (l : Link 4 n) :
    gaussianRemainder s (mean (gaugeAct g U) l)=gaussianRemainder s (mean U l) := by
  have he : ‖mean (gaugeAct g U) l‖=‖mean U l‖ := by
    rw[mean_gauge]
    simp only[norm_mul,norm_quaternion,mul_one,one_mul]
  rw[gaussianRemainder_eq,gaussianRemainder_eq,he]

/-- The smooth remainder vanishes on every flat fine connection, with no
restriction on its periodic holonomy. -/
lemma actual_remainder_flat {n : ℕ} (s : ℝ) (U : Field (doubleIndex n))
    (hU : SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n) U=0) (l : Link 4 n) :
    gaussianRemainder s (mean U l)=0 := by
  have he : mean U l=quaternion (blockField U l) := by
    change SU2WilsonAveragedCurvature.average (fun b=>quaternion (path U l b))=_
    simp only[SU2WilsonAveragedCartanJets.path_flat_eq_block U hU l]
    exact SU2WilsonAveragedCurvature.average_const _
  rw[gaussianRemainder_eq,he,norm_quaternion]
  simp[remainder,radialRemainder]


open Mettapedia.ProbabilityTheory.LogConcave

private lemma deriv2_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (v : E) :
    deriv (deriv (fun t : ℝ=>f (t • v))) 0=fderiv ℝ (fderiv ℝ f) 0 v v := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ=>f (t • v)) (fderiv ℝ f (t • v) v) t := by
    have hh:=((hf.differentiable (by norm_num) (t • v)).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const v)
    convert! hh using 1 <;> simp only[id_eq,one_smul]
  have he : deriv (fun t : ℝ=>f (t • v))=(fun t=>fderiv ℝ f (t • v) v):=
    funext (fun t=>(hd t).deriv)
  have hl : HasDerivAt (fun t : ℝ=>t • v) v 0 := by
    simpa only[id_eq,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const v
  have h:=(hasFDerivAt_directional f hf ((0:ℝ) • v) v).comp_hasDerivAt 0 hl
  rw[he]
  simpa only[zero_smul,one_smul,ContinuousLinearMap.flip_apply,Function.comp_def] using h.deriv

private lemma mixed_deriv_hessian (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    deriv (fun t=>deriv (fun u=>f (t,u)) 0) 0=
      fderiv ℝ (fderiv ℝ f) (0,0) (1,0) (0,1) := by
  have he : (fun t=>deriv (fun u=>f (t,u)) 0)=(fun t=>fderiv ℝ f (t,0) (0,1)) := by
    funext t
    have h:=((hf.differentiable (by norm_num) (t,0)).hasFDerivAt).comp_hasDerivAt 0
      ((hasDerivAt_const (0:ℝ) t).prodMk (hasDerivAt_id (0:ℝ)))
    exact h.deriv
  have hl : HasDerivAt (fun t : ℝ=>(t,(0:ℝ))) ((1,0):ℝ×ℝ) 0 := by
    simpa only[id_eq] using (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))
  have h:=(hasFDerivAt_directional f hf ((0:ℝ),(0:ℝ)) (0,1)).comp_hasDerivAt_of_eq 0 hl rfl
  rw[he]
  simpa only[ContinuousLinearMap.flip_apply,Function.comp_def] using h.deriv

private lemma ordered_mixed_polarization (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    2*deriv (fun t=>deriv (fun u=>f (t,u)) 0) 0=
      deriv (deriv (fun t=>f (t,t))) 0-
        deriv (deriv (fun t=>f (t,0))) 0-deriv (deriv (fun t=>f (0,t))) 0 := by
  let H:=fderiv ℝ (fderiv ℝ f) (0 : ℝ×ℝ)
  have hd:=deriv2_line f hf ((1,0)+(0,1))
  have hx:=deriv2_line f hf (1,0)
  have hy:=deriv2_line f hf (0,1)
  have hm:=mixed_deriv_hessian f hf
  have he:=(hf.contDiffAt (x:=(0,0))).isSymmSndFDerivAt (by norm_num)
  have hs : H (1,0) (0,1)=H (0,1) (1,0):=he (1,0) (0,1)
  have hp : H (1,1) (1,1)=
      H (1,0) (1,0)+H (1,0) (0,1)+H (0,1) (1,0)+H (0,1) (0,1) := by
    have he : ((1,1):ℝ×ℝ)=(1,0)+(0,1):=by ext <;> norm_num
    rw[he]
    simp only[map_add,add_apply]
    ring
  norm_num only[Prod.mk_add_mk,add_zero,zero_add,Prod.smul_mk,smul_eq_mul,mul_zero,mul_one] at hd hx hy
  change _=H (1,1) (1,1) at hd
  change _=H (1,0) (1,0) at hx
  change _=H (0,1) (0,1) at hy
  change _=H (1,0) (0,1) at hm
  linarith only[hd,hx,hy,hm,hp,hs]



local instance quaternionRealStarModule : StarModule ℝ ℍ where
  star_smul r q:=by simpa only[star_trivial] using Quaternion.star_smul r q

private lemma contDiff_walk_param {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (U : X → Field n) (hU : ∀e,ContDiff ℝ 2 (fun x=>quaternion (U x e)))
    (z : Site 4 n) (ds : List (Fin 4)) :
    ContDiff ℝ 2 (fun x=>quaternion (walk (U x) z ds)) := by
  induction ds generalizing z with
  | nil=>simpa only[walk,quaternion_one] using (contDiff_const (c:=(1:ℍ)))
  | cons μ ds ih=>simpa only[walk,quaternion_mul] using (hU (z,μ)).mul (ih (z+step μ))

private lemma contDiff_mean_param {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} (U : X → Field (doubleIndex n))
    (hU : ∀e,ContDiff ℝ 2 (fun x=>quaternion (U x e))) (l : Link 4 n) :
    ContDiff ℝ 2 (fun x=>mean (U x) l) := by
  unfold mean
  apply ContDiff.const_smul
  apply ContDiff.sum
  intro i _
  have hc (z : Site 4 n) : ContDiff ℝ 2 (fun x=>quaternion (connector (U x) z i)):=
    contDiff_walk_param U hU _ _
  have hs : ContDiff ℝ 2 (fun x=>star (quaternion (connector (U x) (l.1+step l.2) i))) :=
    (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (hc (l.1+step l.2))
  simpa only[path,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star] using
    (((hc l.1).mul (hU (cellPoint l.1 i,l.2))).mul
      (hU (cellPoint l.1 i+step l.2,l.2))).mul hs

/-- Two actual left rotations in the displayed noncommutative order. -/
def orderedField {n : ℕ} (U : Field (doubleIndex n))
    (A B : Link 4 (doubleIndex n) → Vector) (p : ℝ × ℝ) : Field (doubleIndex n) :=
  fun e=>expChart (p.1 • A e)*(expChart (p.2 • B e)*U e)

/-- The unchanged kernel remainder evaluated along the ordered rotations. -/
def orderedProfile {n : ℕ} (s : ℝ) (U : Field (doubleIndex n))
    (A B : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) (p : ℝ × ℝ) : ℝ :=
  gaussianRemainder s (mean (orderedField U A B p) l)

lemma contDiff_orderedProfile {n : ℕ} (s : ℝ) (U : Field (doubleIndex n))
    (A B : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) :
    ContDiff ℝ 2 (orderedProfile s U A B l) := by
  apply (contDiff_gaussianRemainder s 2).comp
  apply contDiff_mean_param
  intro e
  have hA:=(contDiff_expChart (A e)).comp (show ContDiff ℝ 2 (Prod.fst : ℝ×ℝ → ℝ) from contDiff_fst)
  have hB:=(contDiff_expChart (B e)).comp (show ContDiff ℝ 2 (Prod.snd : ℝ×ℝ → ℝ) from contDiff_snd)
  simpa only[orderedField,quaternion_mul,Function.comp_def] using
    hA.mul (hB.mul (contDiff_const (c:=quaternion (U e))))

/-- The same full-field estimate for any unit-length link curves with
controlled speed and acceleration. -/
lemma field_second_regulated {β s c : ℝ} (hβ : 1≤β) (hs : 0≤s) (hsβ : s≤8*β)
    (hc : 0<c) {n : ℕ} (U : ℝ → Field (doubleIndex n))
    (a : Link 4 (doubleIndex n) → ℝ)
    (hU : ∀e,UnitCurveJet (fun t=>quaternion (U t e)) 0 (a e)) (l : Link 4 n) :
    (regulator n c β l (U 0))⁻¹*|deriv (deriv
      (fun t=>gaussianRemainder s (mean (U t) l))) 0|≤
      secondRegulatorConstant c*((1/16:ℝ)*∑i : PathIndex,(pathBudget a l i)^2) := by
  rw[regulator_inverse]
  let P (i : PathIndex) (t : ℝ):=quaternion (path (U t) l i)
  have hP (i : PathIndex):=unitCurveJet_path U a 0 hU l i
  have hmean : meanCurve P 0=mean (U 0) l:=rfl
  have h:=gaussianRemainder_mean_second_regulated P (fun i=>pathBudget a l i) 0 hP
    hβ hs hsβ hc (neighborhoodAction_nonneg (U 0) l) (by rw[hmean];exact normDefect_local (U 0) l)
  simpa only[meanCurve,mean,P] using h

private lemma walkSum_add {n : ℕ} (a b : Link 4 n → ℝ) (z : Site 4 n) (ds : List (Fin 4)) :
    SU2WilsonAveragedLinearization.walkSum (a+b) z ds=
      SU2WilsonAveragedLinearization.walkSum a z ds+SU2WilsonAveragedLinearization.walkSum b z ds := by
  induction ds generalizing z with
  | nil=>simp[SU2WilsonAveragedLinearization.walkSum]
  | cons μ ds ih=>simp only[SU2WilsonAveragedLinearization.walkSum,Pi.add_apply,ih];ring

private lemma pathBudget_add {n : ℕ} (a b : Link 4 (doubleIndex n) → ℝ) (l : Link 4 n) (i : PathIndex) :
    pathBudget (a+b) l i=pathBudget a l i+pathBudget b l i := by
  unfold pathBudget
  rw[walkSum_add,walkSum_add]
  simp only[Pi.add_apply]
  ring

private lemma joint_responseBudget_le {n : ℕ} (A B : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) :
    ((1/16:ℝ)*∑i : PathIndex,(pathBudget (fun e=>‖A e‖+‖B e‖) l i)^2)≤
      2*responseBudget A l+2*responseBudget B l := by
  change ((1/16:ℝ)*∑i : PathIndex,(pathBudget ((fun e=>‖A e‖)+(fun e=>‖B e‖)) l i)^2)≤_
  simp_rw[pathBudget_add]
  have h:=sum_le_sum (s:=(univ : Finset PathIndex)) (fun i _=>
    show (pathBudget (fun e=>‖A e‖) l i+pathBudget (fun e=>‖B e‖) l i)^2≤
      2*(pathBudget (fun e=>‖A e‖) l i)^2+2*(pathBudget (fun e=>‖B e‖) l i)^2 from by
      nlinarith only[sq_nonneg (pathBudget (fun e=>‖A e‖) l i-pathBudget (fun e=>‖B e‖) l i)])
  simp only[sum_add_distrib,←mul_sum] at h
  unfold responseBudget
  nlinarith only[h]

/-- Ordered mixed response, including overlapping and coincident sources.
No commutation of the two group rotations is assumed. -/
lemma actual_ordered_mixed_regulated {β s c : ℝ} (hβ : 1≤β) (hs : 0≤s) (hsβ : s≤8*β)
    (hc : 0<c) {n : ℕ} (U : Field (doubleIndex n))
    (A B : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) :
    (regulator n c β l U)⁻¹*|deriv (fun t=>deriv (fun u=>orderedProfile s U A B l (t,u)) 0) 0|≤
      (3/2:ℝ)*secondRegulatorConstant c*(responseBudget A l+responseBudget B l) := by
  let F:=orderedProfile s U A B l
  let w:=(regulator n c β l U)⁻¹
  let C:=secondRegulatorConstant c
  have hw : 0≤w:=by dsimp[w];rw[regulator_inverse];positivity
  have hC : 0≤C:=by dsimp[C,secondRegulatorConstant];positivity
  have hp:=ordered_mixed_polarization F (contDiff_orderedProfile s U A B l)
  let V (t : ℝ):=orderedField U A B (t,t)
  have hV (e : Link 4 (doubleIndex n)) :
      UnitCurveJet (fun t=>quaternion (V t e)) 0 (‖A e‖+‖B e‖) := by
    have h1:=unitCurveJet_linkGeodesic (1:SU2) (A e) 0
    have h2:=unitCurveJet_linkGeodesic (U e) (B e) 0
    simpa only[V,orderedField,linkGeodesic,mul_one,quaternion_mul] using h1.mul h2
  have hd:=field_second_regulated hβ hs hsβ hc V (fun e=>‖A e‖+‖B e‖) hV l
  have hzero : V 0=U := by funext e;simp[V,orderedField]
  rw[hzero] at hd
  have hbd:=joint_responseBudget_le A B l
  have hd' : w*|deriv (deriv (fun t=>F (t,t))) 0|≤C*(2*responseBudget A l+2*responseBudget B l) := by
    exact hd.trans (mul_le_mul_of_nonneg_left hbd hC)
  have ha:=actual_second_regulated hβ hs hsβ hc U A l
  have hb:=actual_second_regulated hβ hs hsβ hc U B l
  have heA : (fun t=>F (t,0))=(fun t=>gaussianRemainder s (mean (fun e=>linkGeodesic (U e) (A e) t) l)) := by
    funext t
    apply congrArg (fun W : Field (doubleIndex n)=>gaussianRemainder s (mean W l))
    funext e
    simp[orderedField,linkGeodesic]
  have heB : (fun t=>F (0,t))=(fun t=>gaussianRemainder s (mean (fun e=>linkGeodesic (U e) (B e) t) l)) := by
    funext t
    apply congrArg (fun W : Field (doubleIndex n)=>gaussianRemainder s (mean W l))
    funext e
    simp[orderedField,linkGeodesic]
  have he : deriv (fun t=>deriv (fun u=>F (t,u)) 0) 0=
      (deriv (deriv (fun t=>F (t,t))) 0-
        deriv (deriv (fun t=>F (t,0))) 0-deriv (deriv (fun t=>F (0,t))) 0)/2 := by
    linarith only[hp]
  change w*|deriv (fun t=>deriv (fun u=>F (t,u)) 0) 0|≤(3/2:ℝ)*C*(responseBudget A l+responseBudget B l)
  rw[he,abs_div]
  norm_num only[abs_of_pos (by norm_num : (0:ℝ)<2)]
  have htriangle:= (abs_sub (deriv (deriv (fun t=>F (t,t))) 0-
        deriv (deriv (fun t=>F (t,0))) 0) (deriv (deriv (fun t=>F (0,t))) 0)).trans
      (add_le_add (abs_sub _ _) le_rfl)
  have htri:=mul_le_mul_of_nonneg_left htriangle hw
  have hha : w*|deriv (deriv (fun t=>F (t,0))) 0|≤C*responseBudget A l:=by rw[heA];exact ha
  have hhb : w*|deriv (deriv (fun t=>F (0,t))) 0|≤C*responseBudget B l:=by rw[heB];exact hb
  rw[←mul_div_assoc]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  nlinarith only[htri,hd',hha,hhb]

/-- Volume-independent sum of local second responses in source mass. -/
lemma actual_second_sum_regulated {β s c : ℝ} (hβ : 1≤β) (hs : 0≤s) (hsβ : s≤8*β)
    (hc : 0<c) {n : ℕ} (U : Field (doubleIndex n))
    (A : Link 4 (doubleIndex n) → Vector) :
    (∑l : Link 4 n,(regulator n c β l U)⁻¹*|deriv (deriv
      (fun t=>gaussianRemainder s (mean (fun e=>linkGeodesic (U e) (A e) t) l))) 0|)≤
      (129*secondRegulatorConstant c)*(∑e,‖A e‖^2) := by
  calc
    _≤∑l : Link 4 n,secondRegulatorConstant c*responseBudget A l:=
      sum_le_sum (fun l _=>actual_second_regulated hβ hs hsβ hc U A l)
    _=secondRegulatorConstant c*∑l : Link 4 n,responseBudget A l:=by rw[mul_sum]
    _≤secondRegulatorConstant c*(129*∑e,‖A e‖^2):=
      mul_le_mul_of_nonneg_left (sum_responseBudget_le A)
        (by unfold secondRegulatorConstant;positivity)
    _=_:=by ring

/-- Volume-independent sum of ordered mixed responses in source mass. -/
lemma actual_ordered_mixed_sum_regulated {β s c : ℝ} (hβ : 1≤β) (hs : 0≤s) (hsβ : s≤8*β)
    (hc : 0<c) {n : ℕ} (U : Field (doubleIndex n))
    (A B : Link 4 (doubleIndex n) → Vector) :
    (∑l : Link 4 n,(regulator n c β l U)⁻¹*
      |deriv (fun t=>deriv (fun u=>orderedProfile s U A B l (t,u)) 0) 0|)≤
      ((387/2:ℝ)*secondRegulatorConstant c)*((∑e,‖A e‖^2)+(∑e,‖B e‖^2)) := by
  calc
    _≤∑l : Link 4 n,(3/2:ℝ)*secondRegulatorConstant c*(responseBudget A l+responseBudget B l):=
      sum_le_sum (fun l _=>actual_ordered_mixed_regulated hβ hs hsβ hc U A B l)
    _=((3/2:ℝ)*secondRegulatorConstant c)*
        ((∑l : Link 4 n,responseBudget A l)+(∑l : Link 4 n,responseBudget B l)):=by
      rw[←mul_sum,sum_add_distrib]
    _≤((3/2:ℝ)*secondRegulatorConstant c)*((129*∑e,‖A e‖^2)+(129*∑e,‖B e‖^2)):=
      mul_le_mul_of_nonneg_left (add_le_add (sum_responseBudget_le A) (sum_responseBudget_le B))
        (by unfold secondRegulatorConstant;positivity)
    _=_:=by ring

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedRegulator
