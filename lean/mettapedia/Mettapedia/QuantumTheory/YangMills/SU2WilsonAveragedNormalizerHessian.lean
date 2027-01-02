import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedNormalizer
import Mathlib.Analysis.Complex.Exponential

/-!
# Uniform nonlinear Hessian bounds for normalized averaged Wilson kernels

The actual tilted SU(2) Haar scalar variance satisfies
`s^2 * Var_s(scalar) <= 104` for every nonnegative parameter. Differentiating
the exact Haar Ward identity pays the second defect moment; no Bessel or
Gaussian law replaces Haar measure.

For the existing radial normalizer remainder, the second radial derivative
lies in `[0,104/r^2]` for `r>0`. Quaternion-center curves retain the complete
acceleration contact. At `r>=1/2`, their second-derivative bound is
`416*norm(q')^2 + 16*norm(q'')`, uniformly in the parameter.

Every common-endpoint connector and all sixteen ordered paths are counted.
Their squared jet budgets sum to at most 2056 times the fine counting mass.
The actual one-step normalization error along arbitrary link geodesics has
second derivative of absolute value at most 65536 times squared link mass.
For arbitrary C² field curves the bound is 131072 times their explicit speed
and acceleration budget. The same coefficient holds through every finite
actual history, with all physical derivatives at the changing volumes kept.
Thus beta-normalized errors are at most epsilon times these budgets above
threshold 65536/epsilon or 131072/epsilon, before volume and finite depth.

These are derivatives of the actual cost relative to Haar measure. Every
field-dependent normalizer and generated prior remains unchanged. The
center-length premise applies at the differentiation point; zero centers
are outside this Hessian estimate. The history budget need not be bounded
in a rescaled coordinate norm independently of depth. No Haar-chart
Jacobian, integrated relative entropy, free-energy barrier or nonlinear
conditional covariance theorem is inferred.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Filter Set
open scoped Quaternion Topology InnerProductSpace ContDiff
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedNormalizerHessian
open SU2WilsonBlockPilot SU2WilsonBlockIntegration SU2WilsonBlockIntegration.Thermal
open SU2WilsonAveragedHessian SU2WilsonAveragedNormalizer SU2WilsonAveragedKernel

private lemma thermal_integrable {f : SU2 → ℝ} (hf : Continuous f) : Integrable f volume :=
  CompactTransferGap.IntegralKernel.integrable_continuous_fun _ hf

lemma ward_parameter_derivative (s : ℝ) :
    (∫ v : SU2, ((1-scalar v^2)+scalar v*(s*(1-scalar v^2)-3*scalar v))*
      Real.exp (s*scalar v))=0 := by
  let f : ℝ → SU2 → ℝ:=fun t v=>(t*(1-scalar v^2)-3*scalar v)*Real.exp (t*scalar v)
  let rate : ℝ → SU2 → ℝ:=fun t v=>
    ((1-scalar v^2)+scalar v*(t*(1-scalar v^2)-3*scalar v))*Real.exp (t*scalar v)
  have hd (t : ℝ) (v : SU2) : HasDerivAt (fun x=>f x v) (rate t v) t := by
    dsimp only [f,rate]
    have hprod:=(((hasDerivAt_id t).mul_const (1-scalar v^2)).sub_const (3*scalar v)).mul
      (((hasDerivAt_id t).mul_const (scalar v)).exp)
    simp only [id_eq,one_mul] at hprod
    convert! hprod using 1 <;> ring
  have h:=Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous
    (volume : Measure SU2) f rate (by dsimp [f,Function.uncurry];fun_prop)
    (by dsimp [rate,Function.uncurry];fun_prop) hd s
  have he (t : ℝ) : (∫v : SU2,f t v)=0:=ward t
  simp_rw [he] at h
  exact h.unique (hasDerivAt_const s 0)

lemma scalar_second_moment : (∫v : SU2,scalar v^2)=(1/4:ℝ) := by
  have h:=ward_parameter_derivative 0
  have he (v : SU2) : ((1-scalar v^2)+scalar v*(0*(1-scalar v^2)-3*scalar v))*
      Real.exp (0*scalar v)=1-4*(scalar v^2):=by simp;ring
  simp_rw [he] at h
  rw [integral_sub (integrable_const _) (thermal_integrable (by fun_prop)),
    integral_const_mul] at h
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul] at h
  linarith

lemma ward_defect (s : ℝ) :
    s*(∫v : SU2,(1-scalar v)^2*(1+scalar v)*Real.exp (s*scalar v))=
      ∫v : SU2,(1-scalar v)*(1+4*scalar v)*Real.exp (s*scalar v) := by
  have h1:=ward s
  have h2:=ward_parameter_derivative s
  have he (v : SU2) :
      (s*(1-scalar v^2)-3*scalar v)*Real.exp (s*scalar v)-
        (((1-scalar v^2)+scalar v*(s*(1-scalar v^2)-3*scalar v))*Real.exp (s*scalar v))=
      s*((1-scalar v)^2*(1+scalar v)*Real.exp (s*scalar v))-
        ((1-scalar v)*(1+4*scalar v)*Real.exp (s*scalar v)):=by ring
  have hh : (∫v : SU2,s*((1-scalar v)^2*(1+scalar v)*Real.exp (s*scalar v))-
      ((1-scalar v)*(1+4*scalar v)*Real.exp (s*scalar v)))=0:=by
    simp_rw [←he]
    rw [integral_sub (thermal_integrable (by fun_prop)) (thermal_integrable (by fun_prop)),h1,h2,sub_self]
  rw [integral_sub (thermal_integrable (by fun_prop)) (thermal_integrable (by fun_prop)),
    integral_const_mul] at hh
  exact sub_eq_zero.mp hh


lemma integral_exp_neg_scalar (s : ℝ) :
    (∫v : SU2,Real.exp (-s*scalar v))=radialZ s 1 := by
  have h:=integral_mul_left_eq_self (μ := (volume : Measure SU2))
    (fun v=>Real.exp (s*scalar v)) (axis 0 Real.pi)
  simpa only [scalar_axis,Real.cos_pi,Real.sin_pi,neg_one_mul,zero_mul,add_zero,
    mul_neg,←neg_mul,radialZ_eq,mul_one] using h

/-- A polynomial lower bound on the actual Haar normalizer, valid also at
zero parameter. The deliberately conservative constant needs no Bessel
function or infinite-product representation. -/
lemma radialZ_ge_quadratic (s : ℝ) : s^2/16≤radialZ s 1 := by
  have hp (v : SU2) : (s*scalar v)^2/2≤Real.exp (s*scalar v)+Real.exp (-s*scalar v) := by
    have h:=Real.pow_div_factorial_le_exp |s*scalar v| (abs_nonneg (s*scalar v)) 2
    norm_num only [Nat.factorial_succ,Nat.factorial_zero,Nat.cast_ofNat,abs_sq] at h
    by_cases hs : 0≤s*scalar v
    · rw [abs_of_nonneg hs] at h
      exact h.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · rw [abs_of_neg (lt_of_not_ge hs)] at h
      have he : -(s*scalar v)=(-s)*scalar v:=by ring
      rw [he] at h
      have hsquare : (-s*scalar v)^2=(s*scalar v)^2:=by ring
      rw [hsquare] at h
      exact h.trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  have h:=integral_mono (thermal_integrable (by fun_prop)) (thermal_integrable (by fun_prop)) hp
  have he (v : SU2) : (s*scalar v)^2/2=(s^2/2)*(scalar v)^2:=by ring
  simp_rw [he] at h
  rw [integral_const_mul,scalar_second_moment,integral_add (thermal_integrable (by fun_prop))
    (thermal_integrable (by fun_prop)),integral_exp_neg_scalar] at h
  have hz : (∫v : SU2,Real.exp (s*scalar v))=radialZ s 1:=by simp [radialZ_eq]
  rw [hz] at h
  linarith

lemma defect_second_pointwise (s a : ℝ) (hs : 0≤s) (ha : -1≤a ∧ a≤1) :
    (1-a)^2*Real.exp (s*a)≤(1-a)^2*(1+a)*Real.exp (s*a)+4 := by
  by_cases h : 0≤a
  · have he:=Real.exp_pos (s*a)
    nlinarith [mul_nonneg h (mul_nonneg (sq_nonneg (1-a)) he.le)]
  · have hex : Real.exp (s*a)≤1:=Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs (le_of_lt (lt_of_not_ge h)))
    have hd : (1-a)^2≤4:=by nlinarith [sq_nonneg (a+1)]
    have hpos : 0≤(1-a)^2*(1+a)*Real.exp (s*a):=
      mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_left hex (sq_nonneg (1-a))]

/-- The actual tilted Haar second defect moment has thermal scale s^-2,
with one constant at every nonnegative parameter. -/
theorem scaled_defect_second_moment_le {s : ℝ} (hs : 0≤s) :
    s^2*(∫v : SU2,(1-scalar v)^2*Real.exp (s*scalar v))≤104*radialZ s 1 := by
  have hd:=integral_mono (thermal_integrable (by fun_prop)) (thermal_integrable (by fun_prop))
    (fun v=>defect_second_pointwise s (scalar v) hs (scalar_bounds v))
  rw [integral_add (thermal_integrable (by fun_prop)) (integrable_const _)] at hd
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul] at hd
  have hw:=ward_defect s
  have hp:=integral_mono (thermal_integrable (by fun_prop)) (thermal_integrable (by fun_prop))
    (fun v=>show (1-scalar v)*(1+4*scalar v)*Real.exp (s*scalar v)≤
      5*((1-scalar v)*Real.exp (s*scalar v)) from by
        have hc:=scalar_bounds v
        nlinarith [mul_nonneg (sub_nonneg.mpr hc.2) (Real.exp_pos (s*scalar v)).le,
          mul_nonneg (sq_nonneg (1-scalar v)) (Real.exp_pos (s*scalar v)).le])
  rw [integral_const_mul] at hp
  have hfirst:=normalizer_coefficient_le hs
  have hZ:=radialZ_pos s 1
  have hdef : (∫v : SU2,(1-scalar v)*Real.exp (s*scalar v))=
      radialZ s 1-radialMoment s 1 := by
    simp_rw [sub_mul,one_mul]
    rw [integral_sub (thermal_integrable (by fun_prop)) (thermal_integrable (by fun_prop))]
    simp [radialZ_eq,radialMoment]
  have hfirst' : s*(radialZ s 1-radialMoment s 1)≤8*radialZ s 1 := by
    have h:=mul_le_mul_of_nonneg_right hfirst hZ.le
    unfold radialMean at h
    field_simp [hZ.ne'] at h
    nlinarith
  rw [hdef] at hp
  have h1:=mul_le_mul_of_nonneg_left hd (sq_nonneg s)
  have h2:=mul_le_mul_of_nonneg_left hp hs
  have hz:=radialZ_ge_quadratic s
  nlinarith


/-- Radial scalar variance under the exact tilted Haar law. -/
def radialVariance (s : ℝ) : ℝ:=radialSecondMoment s 1/radialZ s 1-(radialMean s 1)^2

lemma normalized_square (s a : ℝ) :
    (∫v : SU2,(scalar v-a)^2*Real.exp (s*scalar v))/radialZ s 1=
      radialSecondMoment s 1/radialZ s 1-2*a*radialMean s 1+a^2 := by
  have he (v : SU2) : (scalar v-a)^2*Real.exp (s*scalar v)=
      scalar v^2*Real.exp (s*scalar v)-2*a*(scalar v*Real.exp (s*scalar v))+
        a^2*Real.exp (s*scalar v):=by ring
  simp_rw [he]
  rw [integral_add (thermal_integrable (by fun_prop)) (thermal_integrable (by fun_prop)),
    integral_sub (thermal_integrable (by fun_prop)) (thermal_integrable (by fun_prop)),
    integral_const_mul,integral_const_mul]
  have hz:=radialZ_pos s 1
  have hm : (∫v : SU2,scalar v*Real.exp (s*scalar v))=radialMoment s 1:=by simp [radialMoment]
  have h2 : (∫v : SU2,scalar v^2*Real.exp (s*scalar v))=radialSecondMoment s 1:=by simp [radialSecondMoment]
  have h0 : (∫v : SU2,Real.exp (s*scalar v))=radialZ s 1:=by simp [radialZ_eq]
  rw [hm,h2,h0]
  unfold radialMean
  field_simp [hz.ne']

lemma radialVariance_nonneg (s : ℝ) : 0≤radialVariance s := by
  have h : 0≤(∫v : SU2,(scalar v-radialMean s 1)^2*Real.exp (s*scalar v))/radialZ s 1:=
    div_nonneg (integral_nonneg (fun v=>mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))
      (radialZ_pos s 1).le
  have hn:=normalized_square s (radialMean s 1)
  have he : radialSecondMoment s 1/radialZ s 1-2*radialMean s 1*radialMean s 1+
      (radialMean s 1)^2=radialVariance s:=by unfold radialVariance;ring
  rw [he] at hn
  rw [←hn]
  exact h

theorem scaled_radialVariance_le {s : ℝ} (hs : 0≤s) : s^2*radialVariance s≤104 := by
  have hm:=scaled_defect_second_moment_le hs
  have hz:=radialZ_pos s 1
  have hn:=normalized_square s 1
  have he : (∫v : SU2,(1-scalar v)^2*Real.exp (s*scalar v))/radialZ s 1=
      radialVariance s+(radialMean s 1-1)^2 := by
    have hsq (v : SU2) : (1-scalar v)^2=(scalar v-1)^2:=by ring
    simp_rw [hsq]
    rw [hn]
    unfold radialVariance
    ring
  have hdiv : s^2*((∫v : SU2,(1-scalar v)^2*Real.exp (s*scalar v))/radialZ s 1)≤104 := by
    apply (div_le_iff₀ hz).mpr at hm
    simpa only [mul_div_assoc] using hm
  rw [he] at hdiv
  nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg (radialMean s 1-1))]


lemma radialSecondMoment_scale (s r : ℝ) : radialSecondMoment s r=radialSecondMoment (s*r) 1 := by
  simp [radialSecondMoment]

lemma radialZ_scale (s r : ℝ) : radialZ s r=radialZ (s*r) 1 := by simp [radialZ_eq]

lemma hasDerivAt_radialMean_variance (s r : ℝ) :
    HasDerivAt (radialMean s) (s*radialVariance (s*r)) r := by
  convert hasDerivAt_radialMean s r using 1
  unfold radialVariance
  rw [←radialSecondMoment_scale,←radialZ_scale,←radialMean_scale]
  unfold radialMean
  field_simp [(radialZ_pos s r).ne']

lemma hasDerivAt_radialRemainder (s r : ℝ) :
    HasDerivAt (radialRemainder s) (s*(radialMean s r-1)) r := by
  convert! ((hasDerivAt_log_radialZ s r).sub ((hasDerivAt_id r).const_mul s)).sub_const
    (Real.log (radialZ s 1)-s) using 1 <;> try rfl
  all_goals simp only [mul_one];ring

lemma hasDerivAt_deriv_radialRemainder (s r : ℝ) :
    HasDerivAt (deriv (radialRemainder s)) (s^2*radialVariance (s*r)) r := by
  have he : deriv (radialRemainder s)=fun x=>s*(radialMean s x-1):=
    funext (fun x=>(hasDerivAt_radialRemainder s x).deriv)
  rw [he]
  convert! ((hasDerivAt_radialMean_variance s r).sub_const 1).const_mul s using 1 <;> ring

/-- The true radial remainder has a nonnegative second derivative uniformly
bounded in every nonnegative kernel parameter, away from zero centers. -/
theorem radialRemainder_second_bounds {s r : ℝ} (hs : 0≤s) (hr : 0<r) :
    0≤deriv (deriv (radialRemainder s)) r ∧
      deriv (deriv (radialRemainder s)) r≤104/r^2 := by
  rw [(hasDerivAt_deriv_radialRemainder s r).deriv]
  constructor
  · exact mul_nonneg (sq_nonneg s) (radialVariance_nonneg _)
  · apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    have h:=scaled_radialVariance_le (mul_nonneg hs hr.le)
    nlinarith

/-- On the same center domain as the nonlinear curvature comparison, the
radial Hessian correction is at most 416 before s and every lattice volume. -/
theorem radialRemainder_second_le_fourSixteen {s r : ℝ} (hs : 0≤s) (hr : (1/2:ℝ)≤r) :
    0≤deriv (deriv (radialRemainder s)) r ∧
      deriv (deriv (radialRemainder s)) r≤416 := by
  have h:=radialRemainder_second_bounds hs (by linarith : 0<r)
  constructor
  · exact h.1
  · have hsq : (1/4:ℝ)≤r^2:=by nlinarith
    exact h.2.trans ((div_le_iff₀ (sq_pos_of_pos (show 0<r by linarith))).mpr (by nlinarith))


lemma radialRemainder_first_bounds {s r : ℝ} (hs : 0≤s) (hr : 0<r) :
    -8/r≤deriv (radialRemainder s) r ∧ deriv (radialRemainder s) r≤0 := by
  rw [(hasDerivAt_radialRemainder s r).deriv]
  have hc:=normalizer_coefficient_le (mul_nonneg hs hr.le)
  rw [←radialMean_scale] at hc
  constructor
  · apply (div_le_iff₀ hr).mpr
    nlinarith
  · exact mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr (radialMean_le_one s r))

lemma radialRemainder_deriv_abs_le {s r : ℝ} (hs : 0≤s) (hr : 0<r) :
    |deriv (radialRemainder s) r|≤8/r := by
  have h:=radialRemainder_first_bounds hs hr
  rw [abs_of_nonpos h.2]
  have hl:=h.1
  rw [neg_div] at hl
  linarith

/-- Exact radial chain rule, retaining the radial acceleration contact. -/
lemma radialRemainder_curve_second {r : ℝ → ℝ} {x : ℝ} (hr : ContDiffAt ℝ 2 r x) (s : ℝ) :
    HasDerivAt (deriv (fun t=>radialRemainder s (r t)))
      ((deriv (deriv (radialRemainder s)) (r x))*(deriv r x)^2+
        (deriv (radialRemainder s) (r x))*deriv (deriv r) x) x := by
  have hd : HasDerivAt r (deriv r x) x:=(hr.differentiableAt (by norm_num)).hasDerivAt
  have hdc : ContDiffAt ℝ 1 (deriv r) x:=hr.derivWithin (by norm_num)
  have hdd:=(hdc.differentiableAt (by norm_num)).hasDerivAt
  have hh:=((hasDerivAt_deriv_radialRemainder s (r x)).comp x hd).mul hdd
  rw [←(hasDerivAt_deriv_radialRemainder s (r x)).deriv] at hh
  simp only [Function.comp_apply] at hh
  have hh' : HasDerivAt (fun t=>deriv (radialRemainder s) (r t)*deriv r t)
      (deriv (deriv (radialRemainder s)) (r x)*(deriv r x)^2+
        deriv (radialRemainder s) (r x)*deriv (deriv r) x) x:=by
    convert! hh using 1 <;> ring
  apply hh'.congr_of_eventuallyEq
  filter_upwards [hr.eventually (by norm_num)] with t ht
  rw [(hasDerivAt_radialRemainder s (r t)).deriv]
  exact ((hasDerivAt_radialRemainder s (r t)).comp t
    (ht.differentiableAt (by norm_num)).hasDerivAt).deriv

/-- Uniform in s, for an actual radius curve. No radial acceleration term
is discarded and no finite-temperature covariance bound is assumed. -/
theorem radialRemainder_curve_second_bound {r : ℝ → ℝ} {x : ℝ} (hr : ContDiffAt ℝ 2 r x)
    {s : ℝ} (hs : 0≤s) (hhalf : (1/2:ℝ)≤r x) :
    |deriv (deriv (fun t=>radialRemainder s (r t))) x|≤
      416*(deriv r x)^2+16*|deriv (deriv r) x| := by
  rw [(radialRemainder_curve_second hr s).deriv]
  have h1:=radialRemainder_deriv_abs_le hs (by linarith : 0<r x)
  have h2:=radialRemainder_second_le_fourSixteen hs hhalf
  have hfirst : |deriv (radialRemainder s) (r x)|≤16:=h1.trans
    ((div_le_iff₀ (show 0<r x by linarith)).mpr (by linarith))
  calc
    _≤|deriv (deriv (radialRemainder s)) (r x)*(deriv r x)^2|+
        |deriv (radialRemainder s) (r x)*deriv (deriv r) x|:=abs_add_le _ _
    _≤416*(deriv r x)^2+16*|deriv (deriv r) x|:=by
      rw [abs_mul,abs_mul,abs_of_nonneg h2.1,abs_of_nonneg (sq_nonneg (deriv r x))]
      exact add_le_add (mul_le_mul_of_nonneg_right h2.2 (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hfirst (abs_nonneg _))


lemma hasDerivAt_deriv_norm_general {f : ℝ → ℍ} (hf : ContDiff ℝ 2 f) {x : ℝ}
    (hne : f x≠0) :
    HasDerivAt (deriv (fun t=>‖f t‖))
      ((‖deriv f x‖^2-(deriv (fun t=>‖f t‖) x)^2+
        ⟪f x,deriv (deriv f) x⟫_ℝ)/‖f x‖) x := by
  have hd (t : ℝ) : HasDerivAt f (deriv f t) t:=
    (hf.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hdd:=hf.differentiable_deriv_two.differentiableAt.hasDerivAt (x:=x)
  have hn:=SU2WilsonAveragedHessian.hasDerivAt_norm (hd x) hne
  have hi:=(hd x).inner ℝ hdd
  have hh:=hi.div hn (norm_ne_zero_iff.mpr hne)
  have he : (fun t=>⟪f t,deriv f t⟫_ℝ/‖f t‖)=ᶠ[𝓝 x] deriv (fun t=>‖f t‖) := by
    filter_upwards [hf.continuous.continuousAt.eventually_ne hne] with t ht
    exact (SU2WilsonAveragedHessian.hasDerivAt_norm (hd t) ht).deriv.symm
  have hh':=hh.congr_of_eventuallyEq he.symm
  convert! hh' using 1
  rw [hn.deriv,real_inner_self_eq_norm_sq]
  field_simp [norm_ne_zero_iff.mpr hne]
  <;> ring

lemma deriv_norm_sq_le {f : ℝ → ℍ} (hf : Differentiable ℝ f) {x : ℝ} (hne : f x≠0) :
    (deriv (fun t=>‖f t‖) x)^2≤‖deriv f x‖^2 := by
  rw [(SU2WilsonAveragedHessian.hasDerivAt_norm hf.differentiableAt.hasDerivAt hne).deriv]
  have h:=abs_real_inner_le_norm (f x) (deriv f x)
  have hv : |⟪f x,deriv f x⟫_ℝ/‖f x‖|≤‖deriv f x‖:=by
    rw [abs_div,abs_norm]
    exact (div_le_iff₀ (norm_pos_iff.mpr hne)).mpr (by nlinarith)
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hv


/-- The actual quaternion-center correction has a uniformly bounded
Hessian away from zero. Both tangent speed and acceleration contacts are
retained, and the estimate precedes every nonnegative s. -/
theorem normalizer_curve_second_bound {f : ℝ → ℍ} (hf : ContDiff ℝ 2 f) {x s : ℝ}
    (hs : 0≤s) (hne : f x≠0) :
    |deriv (deriv (fun t=>radialRemainder s ‖f t‖)) x|≤
      (104/‖f x‖^2)*‖deriv f x‖^2+(8/‖f x‖)*‖deriv (deriv f) x‖ := by
  let r:=‖f x‖
  let v:=deriv (fun t=>‖f t‖) x
  let m:=‖deriv f x‖^2
  let z:=⟪f x,deriv (deriv f) x⟫_ℝ
  let a:=deriv (deriv (radialRemainder s)) r
  let d:=deriv (radialRemainder s) r
  have hr : 0<r:=norm_pos_iff.mpr hne
  have hv : v^2≤m:=deriv_norm_sq_le (hf.differentiable (by norm_num)) hne
  have hdc:=radialRemainder_curve_second (hf.contDiffAt.norm ℝ hne) s
  rw [(hasDerivAt_deriv_norm_general hf hne).deriv] at hdc
  rw [hdc.deriv]
  change |a*v^2+d*((m-v^2+z)/r)|≤(104/r^2)*m+(8/r)*‖deriv (deriv f) x‖
  have ha:=radialRemainder_second_bounds hs hr
  have hd:=radialRemainder_deriv_abs_le hs hr
  have hz : |z/r|≤‖deriv (deriv f) x‖:=by
    rw [abs_div,abs_of_pos hr]
    apply (div_le_iff₀ hr).mpr
    exact (abs_real_inner_le_norm _ _).trans_eq (mul_comm _ _)
  have hdr : |d/r|≤8/r^2:=by
    rw [abs_div,abs_of_pos hr]
    have h:=div_le_div_of_nonneg_right hd hr.le
    simpa only [div_div,pow_two] using h
  have he : a*v^2+d*((m-v^2+z)/r)=a*v^2+(d/r)*(m-v^2)+d*(z/r):=by ring
  rw [he]
  calc
    _≤|a*v^2|+|(d/r)*(m-v^2)|+|d*(z/r)|:=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _≤(104/r^2)*v^2+(8/r^2)*(m-v^2)+(8/r)*‖deriv (deriv f) x‖:=by
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg (sq_nonneg v),
        abs_of_nonneg (sub_nonneg.mpr hv)]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha.2 (sq_nonneg v))
        (mul_le_mul_of_nonneg_right hdr (sub_nonneg.mpr hv)))
        (mul_le_mul hd hz (abs_nonneg _) (by positivity))
    _≤_:=by
      have hc : 8/r^2≤104/r^2:=div_le_div_of_nonneg_right (by norm_num) (sq_nonneg r)
      have h:=mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hv)
      nlinarith

/-- A fixed center domain gives the parameter-independent constants 416 and 16. -/
theorem normalizer_curve_second_bound_half {f : ℝ → ℍ} (hf : ContDiff ℝ 2 f) {x s : ℝ}
    (hs : 0≤s) (hhalf : (1/2:ℝ)≤‖f x‖) :
    |deriv (deriv (fun t=>radialRemainder s ‖f t‖)) x|≤
      416*‖deriv f x‖^2+16*‖deriv (deriv f) x‖ := by
  have hr : 0<‖f x‖:=by linarith
  have h:=normalizer_curve_second_bound hf hs (norm_pos_iff.mp hr)
  have h1 : 104/‖f x‖^2≤416:=(div_le_iff₀ (sq_pos_of_pos hr)).mpr (by nlinarith)
  have h2 : 8/‖f x‖≤16:=(div_le_iff₀ hr).mpr (by linarith)
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
    (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)))


/-! Ordered noncommutative path jets. -/

local instance quaternionRealStarModule : StarModule ℝ ℍ where
  star_smul r q:=by simpa only [star_trivial] using Quaternion.star_smul r q

structure UnitCurveJet (f : ℝ → ℍ) (x a : ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  unit : ∀t,‖f t‖=1
  nonneg : 0≤a
  speed : ‖deriv f x‖≤a
  acceleration : ‖deriv (deriv f) x‖≤a^2

lemma UnitCurveJet.const (v : SU2) (x : ℝ) :
    UnitCurveJet (fun _ : ℝ=>SU2WilsonCoordinates.quaternion v) x 0 where
  smooth:=contDiff_const
  unit:=fun _=>SU2WilsonCoordinates.norm_quaternion v
  nonneg:=le_rfl
  speed:=by simp
  acceleration:=by simp

lemma UnitCurveJet.mul {f g : ℝ → ℍ} {x a b : ℝ}
    (hf : UnitCurveJet f x a) (hg : UnitCurveJet g x b) :
    UnitCurveJet (fun t=>f t*g t) x (a+b) := by
  have hfd (t : ℝ) : HasDerivAt f (deriv f t) t:=
    (hf.smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hgd (t : ℝ) : HasDerivAt g (deriv g t) t:=
    (hg.smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have he : deriv (fun t=>f t*g t)=fun t=>deriv f t*g t+f t*deriv g t:=
    funext (fun t=>((hfd t).mul (hgd t)).deriv)
  have hfdd:=hf.smooth.differentiable_deriv_two.differentiableAt.hasDerivAt (x:=x)
  have hgdd:=hg.smooth.differentiable_deriv_two.differentiableAt.hasDerivAt (x:=x)
  have hsecond:=((hfdd.mul (hgd x)).add ((hfd x).mul hgdd)).deriv
  change deriv (fun t=>deriv f t*g t+f t*deriv g t) x=_ at hsecond
  constructor
  · exact hf.smooth.mul hg.smooth
  · intro t
    rw [norm_mul,hf.unit,hg.unit,mul_one]
  · exact add_nonneg hf.nonneg hg.nonneg
  · rw [he]
    calc
      _≤‖deriv f x*g x‖+‖f x*deriv g x‖:=norm_add_le _ _
      _=‖deriv f x‖+‖deriv g x‖:=by rw [norm_mul,norm_mul,hf.unit,hg.unit,mul_one,one_mul]
      _≤_:=add_le_add hf.speed hg.speed
  · rw [he]
    rw [hsecond]
    calc
      _≤(‖deriv (deriv f) x*g x‖+‖deriv f x*deriv g x‖)+
          (‖deriv f x*deriv g x‖+‖f x*deriv (deriv g) x‖):=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
      _=‖deriv (deriv f) x‖+2*(‖deriv f x‖*‖deriv g x‖)+‖deriv (deriv g) x‖:=by
        rw [norm_mul,norm_mul,norm_mul,hf.unit,hg.unit,mul_one,one_mul]
        ring
      _≤a^2+2*(a*b)+b^2:=by
        have h:=mul_le_mul hf.speed hg.speed (norm_nonneg _) hf.nonneg
        nlinarith [hf.acceleration,hg.acceleration]
      _=(a+b)^2:=by ring

lemma UnitCurveJet.conjugate {f : ℝ → ℍ} {x a : ℝ} (hf : UnitCurveJet f x a) :
    UnitCurveJet (fun t=>star (f t)) x a := by
  have he : deriv (fun t=>star (f t))=fun t=>star (deriv f t):=by
    funext t
    exact (((hf.smooth.differentiable (by norm_num)).differentiableAt.hasDerivAt).star).deriv
  constructor
  · exact (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp hf.smooth
  · intro t
    rw [norm_star,hf.unit]
  · exact hf.nonneg
  · rw [he,norm_star]
    exact hf.speed
  · rw [he,((hf.smooth.differentiable_deriv_two.differentiableAt.hasDerivAt (x:=x)).star).deriv,norm_star]
    exact hf.acceleration

open SU2WilsonCoordinates StrongCouplingCrossing WilsonDyadicGeometry
open SU2WilsonAveragedPaths SU2WilsonAveragedLinearization MaxwellAveragedBlock

/-- Left group geodesics through an arbitrary fine field, with all three
Lie algebra directions retained. -/
def linkGeodesic (U : SU2) (A : Vector) (t : ℝ) : SU2:=expChart (t • A)*U

lemma unitCurveJet_linkGeodesic (U : SU2) (A : Vector) (x : ℝ) :
    UnitCurveJet (fun t=>quaternion (linkGeodesic U A t)) x ‖A‖ := by
  have he (t : ℝ) : quaternion (linkGeodesic U A t)=
      NormedSpace.exp (t • imaginary A)*quaternion U:=by
    simp only [linkGeodesic,quaternion_mul,quaternion_expChart,map_smul]
  have hd (t : ℝ) : HasDerivAt (fun y=>quaternion (linkGeodesic U A y))
      (imaginary A*quaternion (linkGeodesic U A t)) t:=by
    simp_rw [he]
    simpa only [mul_assoc] using
      (hasDerivAt_exp_smul_const' (imaginary A) t).mul_const (quaternion U)
  have hder : deriv (fun t=>quaternion (linkGeodesic U A t))=
      fun t=>imaginary A*quaternion (linkGeodesic U A t):=funext (fun t=>(hd t).deriv)
  constructor
  · simp_rw [he]
    have hc : ContDiff ℝ 2 (fun t : ℝ=>t • imaginary A):=contDiff_id.smul contDiff_const
    exact ((contDiff_quaternion_exp.of_le (by norm_num)).comp hc).mul contDiff_const
  · exact fun t=>norm_quaternion _
  · exact norm_nonneg _
  · rw [hder,norm_mul,norm_imaginary,norm_quaternion,mul_one]
  · rw [hder,((hd x).const_mul (imaginary A)).deriv,norm_mul,norm_mul,
      norm_imaginary,norm_quaternion,mul_one,pow_two]

lemma unitCurveJet_walk {n : ℕ} (U : ℝ → Link 4 n → SU2) (a : Link 4 n → ℝ) (x : ℝ)
    (hU : ∀e,UnitCurveJet (fun t=>quaternion (U t e)) x (a e))
    (z : Site 4 n) (ds : List (Fin 4)) :
    UnitCurveJet (fun t=>quaternion (walk (U t) z ds)) x (walkSum a z ds) := by
  induction ds generalizing z with
  | nil=>exact UnitCurveJet.const 1 x
  | cons μ ds ih=>
    simpa only [walk,walkSum,quaternion_mul] using (hU (z,μ)).mul (ih (z+step μ))

def pathBudget {n : ℕ} (a : Link 4 (doubleIndex n) → ℝ) (l : Link 4 n) (ε : PathIndex) : ℝ:=
  walkSum a (doubleSite l.1) (directions ε)+a (cellPoint l.1 ε,l.2)+
    a (cellPoint l.1 ε+step l.2,l.2)+walkSum a (doubleSite (l.1+step l.2)) (directions ε)

lemma unitCurveJet_path {n : ℕ} (U : ℝ → Link 4 (doubleIndex n) → SU2)
    (a : Link 4 (doubleIndex n) → ℝ) (x : ℝ)
    (hU : ∀e,UnitCurveJet (fun t=>quaternion (U t e)) x (a e))
    (l : Link 4 n) (ε : PathIndex) :
    UnitCurveJet (fun t=>quaternion (path (U t) l ε)) x (pathBudget a l ε) := by
  have hc (z : Site 4 n):=unitCurveJet_walk U a x hU (doubleSite z) (directions ε)
  have h:=(((hc l.1).mul (hU (cellPoint l.1 ε,l.2))).mul
    (hU (cellPoint l.1 ε+step l.2,l.2))).mul (hc (l.1+step l.2)).conjugate
  simpa only [path,connector,quaternion_mul,quaternion_inv_star,pathBudget] using h


/-! The complete cell incidence, rather than a count of torus sites. -/

def prefixCell (ε : PathIndex) (μ : Fin 4) : PathIndex:=fun i=>if i<μ then ε i else 0

def cellMass {n : ℕ} (a : Link 4 (doubleIndex n) → ℝ) (x : Site 4 n) : ℝ:=
  ∑ε : PathIndex,∑μ : Fin 4,a (cellPoint x ε,μ)^2

lemma cellMass_nonneg {n : ℕ} (a : Link 4 (doubleIndex n) → ℝ) (x : Site 4 n) : 0≤cellMass a x:=
  Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))

lemma cellPoint_eq_embed_corner {n : ℕ} (x : Site 4 n) (ε : PathIndex) :
    cellPoint x ε=WilsonMaxwellBlock.embed x (WilsonMaxwellBlock.Cell.corner ε) := by
  funext i
  simp [cellPoint,cellOffset,WilsonMaxwellBlock.embed,WilsonMaxwellBlock.Cell.corner_apply,doubleSite]

lemma embed_pathOrigin_corner {n : ℕ} (x : Site 4 n) (ε : PathIndex) (μ : Fin 4) :
    WilsonMaxwellBlock.embed x (WilsonMaxwellBlock.Cell.pathOrigin (WilsonMaxwellBlock.Cell.corner ε) μ)=
      cellPoint x (prefixCell ε μ) := by
  funext i
  have hne : WilsonMaxwellBlock.Cell.corner ε i≠2:=by
    intro h
    have hh:=congrArg Fin.val h
    rw [WilsonMaxwellBlock.Cell.corner_apply] at hh
    have hi:=(ε i).isLt
    norm_num at hh
    omega
  simp only [WilsonMaxwellBlock.embed,WilsonMaxwellBlock.Cell.pathOrigin_apply,hne,ite_false,
    cellPoint,cellOffset,Pi.add_apply,doubleSite,prefixCell]
  split_ifs <;> simp [WilsonMaxwellBlock.Cell.corner_apply]

lemma connectorBudget_eq {n : ℕ} (a : Link 4 (doubleIndex n) → ℝ) (x : Site 4 n) (ε : PathIndex) :
    walkSum a (doubleSite x) (directions ε)=
      ∑μ : Fin 4,if ε μ=1 then a (cellPoint x (prefixCell ε μ),μ) else 0 := by
  rw [walkSum_connector,cellPoint_eq_embed_corner,WilsonMaxwellBlock.gaugePotential_embed]
  unfold WilsonMaxwellBlock.Cell.potential
  apply Finset.sum_congr rfl
  intro μ _
  change (if WilsonMaxwellBlock.Cell.corner ε μ=1 then
    a (WilsonMaxwellBlock.embed x (WilsonMaxwellBlock.Cell.pathOrigin (WilsonMaxwellBlock.Cell.corner ε) μ),μ)
    else 0)=_
  rw [embed_pathOrigin_corner]
  have he : WilsonMaxwellBlock.Cell.corner ε μ=1 ↔ ε μ=1:=by
    rw [Fin.ext_iff,Fin.ext_iff,WilsonMaxwellBlock.Cell.corner_apply]
    norm_num
  simp only [he]

lemma connectorBudget_sq_le {n : ℕ} (a : Link 4 (doubleIndex n) → ℝ) (x : Site 4 n) (ε : PathIndex) :
    (walkSum a (doubleSite x) (directions ε))^2≤4*cellMass a x := by
  rw [connectorBudget_eq]
  have h:=sq_sum_le_card_mul_sum_sq (s:=Finset.univ)
    (f:=fun μ : Fin 4=>if ε μ=1 then a (cellPoint x (prefixCell ε μ),μ) else 0)
  simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hp (μ : Fin 4) : (if ε μ=1 then a (cellPoint x (prefixCell ε μ),μ) else 0)^2≤
      ∑η : PathIndex,a (cellPoint x η,μ)^2 := by
    split_ifs
    · exact Finset.single_le_sum (f:=fun η : PathIndex=>a (cellPoint x η,μ)^2) (fun η _=>sq_nonneg _) (Finset.mem_univ (prefixCell ε μ))
    · simpa only [zero_pow (by decide : 2≠0)] using
        (Finset.sum_nonneg (fun η (_ : η∈(Finset.univ : Finset PathIndex))=>sq_nonneg (a (cellPoint x η,μ))))
  calc
    _≤∑μ : Fin 4,∑η : PathIndex,a (cellPoint x η,μ)^2:=Finset.sum_le_sum (fun μ _=>hp μ)
    _=cellMass a x:=by rw [Finset.sum_comm];rfl

lemma sum_cellMass {n : ℕ} (a : Link 4 (doubleIndex n) → ℝ) :
    (∑x : Site 4 n,cellMass a x)=MaxwellAveragedGap.mass a := by
  have h:=SU2WilsonAveragedHessian.sum_cells_mass a
  rw [Fintype.sum_prod_type] at h
  calc
    _=∑x : Site 4 n,∑μ : Fin 4,∑ε : PathIndex,a (cellPoint x ε,μ)^2:=by
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _=_:=h


lemma sum_connectorBudget_sq_le {n : ℕ} (a : Link 4 (doubleIndex n) → ℝ) :
    (∑l : Link 4 n,∑ε : PathIndex,(walkSum a (doubleSite l.1) (directions ε))^2)≤
      256*MaxwellAveragedGap.mass a := by
  have h:=Finset.sum_le_sum (fun l (_ : l∈(Finset.univ : Finset (Link 4 n)))=>
    Finset.sum_le_sum (fun ε (_ : ε∈(Finset.univ : Finset PathIndex))=>connectorBudget_sq_le a l.1 ε))
  apply h.trans_eq
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin]
  norm_num [PathIndex,MaxwellAveragedBlock.Cell] at *
  simp only [←Finset.mul_sum]
  rw [sum_cellMass]
  ring

lemma sum_endpoint_connectorBudget_sq_le {n : ℕ} (a : Link 4 (doubleIndex n) → ℝ) :
    (∑l : Link 4 n,∑ε : PathIndex,(walkSum a (doubleSite (l.1+step l.2)) (directions ε))^2)≤
      256*MaxwellAveragedGap.mass a := by
  have h:=Finset.sum_le_sum (fun l (_ : l∈(Finset.univ : Finset (Link 4 n)))=>
    Finset.sum_le_sum (fun ε (_ : ε∈(Finset.univ : Finset PathIndex))=>connectorBudget_sq_le a (l.1+step l.2) ε))
  apply h.trans_eq
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have he (μ : Fin 4) : (∑x : Site 4 n,16*(4*cellMass a (x+step μ)))=
      ∑x : Site 4 n,16*(4*cellMass a x):=
    Equiv.sum_comp (Equiv.addRight (step μ)) (fun x=>16*(4*cellMass a x))
  norm_num only [PathIndex,MaxwellAveragedBlock.Cell,Fintype.card_fun,Fintype.card_fin,
    Nat.pow_succ,Nat.pow_zero,one_mul] at *
  simp_rw [he]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [←Finset.mul_sum]
  rw [sum_cellMass]
  ring

lemma four_sum_sq_le (a b c d : ℝ) : (a+b+c+d)^2≤4*(a^2+b^2+c^2+d^2) := by
  nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),sq_nonneg (b-c),
    sq_nonneg (b-d),sq_nonneg (c-d)]

/-- The complete path overlap is bounded before volume. Ordered connectors
at both endpoints and the two translated links are all counted. -/
theorem sum_pathBudget_sq_le {n : ℕ} (a : Link 4 (doubleIndex n) → ℝ) :
    (∑l : Link 4 n,∑ε : PathIndex,(pathBudget a l ε)^2)≤2056*MaxwellAveragedGap.mass a := by
  have hp (l : Link 4 n) (ε : PathIndex) := four_sum_sq_le
    (walkSum a (doubleSite l.1) (directions ε)) (a (cellPoint l.1 ε,l.2))
    (a (cellPoint l.1 ε+step l.2,l.2)) (walkSum a (doubleSite (l.1+step l.2)) (directions ε))
  have h:=Finset.sum_le_sum (fun l (_ : l∈(Finset.univ : Finset (Link 4 n)))=>
    Finset.sum_le_sum (fun ε (_ : ε∈(Finset.univ : Finset PathIndex))=>hp l ε))
  simp_rw [pathBudget] at *
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at h
  have h1:=sum_connectorBudget_sq_le a
  have h2:=sum_endpoint_connectorBudget_sq_le a
  have he1:=SU2WilsonAveragedHessian.sum_cells_mass a
  have he2:=SU2WilsonAveragedHessian.sum_cells_shift_mass a
  rw [he1,he2] at h
  nlinarith


lemma meanCurve_jet_bounds (P : PathIndex → ℝ → ℍ) (a : PathIndex → ℝ) (x : ℝ)
    (hP : ∀ε,UnitCurveJet (P ε) x (a ε)) :
    ‖deriv (meanCurve P) x‖^2≤(1/16:ℝ)*∑ε,a ε^2 ∧
      ‖deriv (deriv (meanCurve P)) x‖≤(1/16:ℝ)*∑ε,a ε^2 := by
  have hs : 0≤∑ε : PathIndex,a ε:=Finset.sum_nonneg (fun ε _=>(hP ε).nonneg)
  have h1 : ‖deriv (meanCurve P) x‖≤(1/16:ℝ)*∑ε,a ε := by
    rw [deriv_meanCurve _ (fun ε=>(hP ε).smooth.differentiable (by norm_num)),norm_smul]
    norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/16)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun ε _=>(hP ε).speed))
  have hc:=sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=a)
  norm_num [PathIndex,MaxwellAveragedBlock.Cell] at hc
  constructor
  · have hh:=(sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num : (0:ℝ)≤1/16) hs)).mpr h1
    nlinarith
  · rw [deriv_deriv_meanCurve _ (fun ε=>(hP ε).smooth),norm_smul]
    norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/16)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun ε _=>(hP ε).acceleration))

lemma normalizer_path_second_le {n : ℕ} (U : ℝ → Link 4 (doubleIndex n) → SU2)
    (a : Link 4 (doubleIndex n) → ℝ) (x : ℝ)
    (hU : ∀e,UnitCurveJet (fun t=>quaternion (U t e)) x (a e)) {s : ℝ} (hs : 0≤s)
    (l : Link 4 n) (hhalf : (1/2:ℝ)≤‖mean (U x) l‖) :
    |deriv (deriv (fun t=>radialRemainder s ‖mean (U t) l‖)) x|≤
      27*∑ε : PathIndex,(pathBudget a l ε)^2 := by
  let P : PathIndex → ℝ → ℍ:=fun ε t=>quaternion (path (U t) l ε)
  have hP (ε : PathIndex):=unitCurveJet_path U a x hU l ε
  have hm : ContDiff ℝ 2 (meanCurve P):=contDiff_meanCurve P (fun ε=>(hP ε).smooth)
  have h:=normalizer_curve_second_bound_half hm hs hhalf
  have hh:=meanCurve_jet_bounds P (fun ε=>pathBudget a l ε) x hP
  exact h.trans (by nlinarith [hh.1,hh.2])

/-- Every ordered path and overlap is counted. The constant 65536 is
independent of volume, parameter and all coarse/fine background fields. -/
theorem normalizer_step_second_bound {n : ℕ} (U : ℝ → Link 4 (doubleIndex n) → SU2)
    (a : Link 4 (doubleIndex n) → ℝ)
    (hU : ∀e,UnitCurveJet (fun t=>quaternion (U t e)) 0 (a e)) {s : ℝ} (hs : 0≤s)
    (hhalf : ∀l : Link 4 n,(1/2:ℝ)≤‖mean (U 0) l‖) :
    |deriv (deriv (fun t=>∑l : Link 4 n,radialRemainder s ‖mean (U t) l‖)) 0|≤
      65536*MaxwellAveragedGap.mass a := by
  let f (l : Link 4 n) (t : ℝ):=radialRemainder s ‖mean (U t) l‖
  have hM (l : Link 4 n) : ContDiff ℝ 2 (fun t=>mean (U t) l):=
    contDiff_meanCurve (fun ε t=>quaternion (path (U t) l ε))
      (fun ε=>(unitCurveJet_path U a 0 hU l ε).smooth)
  have hn (l : Link 4 n) : mean (U 0) l≠0:=norm_ne_zero_iff.mp (ne_of_gt (by linarith [hhalf l]))
  have hf (l : Link 4 n) : ∀ᶠt : ℝ in 𝓝 (0:ℝ),DifferentiableAt ℝ (f l) t := by
    filter_upwards [(hM l).continuous.continuousAt.eventually_ne (hn l)] with t ht
    exact ((hasDerivAt_radialRemainder s ‖mean (U t) l‖).comp t
      (h := fun r => ‖mean (U r) l‖) (SU2WilsonAveragedHessian.hasDerivAt_norm
        ((hM l).differentiable (by norm_num)).differentiableAt.hasDerivAt ht)).differentiableAt
  have hd (l : Link 4 n) : HasDerivAt (deriv (f l)) (deriv (deriv (f l)) 0) 0:=by
    exact (radialRemainder_curve_second ((hM l).contDiffAt.norm ℝ (hn l)) s).differentiableAt.hasDerivAt
  have hsum:=hasDerivAt_deriv_sum f (fun l=>deriv (deriv (f l)) 0) hf hd
  rw [hsum.deriv]
  calc
    _≤∑l : Link 4 n,|deriv (deriv (f l)) 0|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑l : Link 4 n,27*∑ε : PathIndex,(pathBudget a l ε)^2:=
      Finset.sum_le_sum (fun l _=>normalizer_path_second_le U a 0 hU hs l (hhalf l))
    _=27*(∑l : Link 4 n,∑ε : PathIndex,(pathBudget a l ε)^2):=(Finset.mul_sum ..).symm
    _≤27*(2056*MaxwellAveragedGap.mass a):=
      mul_le_mul_of_nonneg_left (sum_pathBudget_sq_le a) (by norm_num)
    _≤_:=by nlinarith [MaxwellAveragedGap.mass_nonneg a]


open SU2WilsonAveragedClassical SU2WilsonAveragedBlock

/-- Nonlinear, actual one-step Wilson cost. The full field-dependent
normalizer is retained. The coarse curve is arbitrary because its entire
contribution cancels in this exact cost difference. -/
theorem jointCost_second_error_geodesic {n : ℕ} (U : Field (doubleIndex n))
    (V : ℝ → Field n) (A : Link 4 (doubleIndex n) → Vector) {α β : ℝ}
    (hs : 0≤α*β) (hhalf : ∀l : Link 4 n,(1/2:ℝ)≤‖mean U l‖) :
    |deriv (deriv (fun t=>jointCost β α (V t) (fun e=>linkGeodesic (U e) (A e) t)-
      β*classicalAction α (V t) (fun e=>linkGeodesic (U e) (A e) t))) 0|≤
      65536*∑e : Link 4 (doubleIndex n),‖A e‖^2 := by
  have he : (fun t=>jointCost β α (V t) (fun e=>linkGeodesic (U e) (A e) t)-
      β*classicalAction α (V t) (fun e=>linkGeodesic (U e) (A e) t))=
      (fun t=>∑l : Link 4 n,radialRemainder (α*β) ‖mean (fun e=>linkGeodesic (U e) (A e) t) l‖):=
    funext (fun t=>jointCost_sub_classicalAction β α (V t) _)
  rw [he]
  apply normalizer_step_second_bound (a:=fun e=>‖A e‖) _
    (fun e=>unitCurveJet_linkGeodesic (U e) (A e) 0) hs
  simpa only [linkGeodesic,zero_smul,expChart_zero,one_mul] using hhalf

/-- A quantitative beta-normalized error with the threshold chosen before
volume, fine/coarse data and rotation frames. -/
theorem jointCost_second_error_small {ε α β : ℝ} (hε : 0<ε) (hα : 0≤α)
    (hβ : 65536/ε≤β) (n : ℕ) (U : Field (doubleIndex n))
    (V : ℝ → Field n) (A : Link 4 (doubleIndex n) → Vector)
    (hhalf : ∀l : Link 4 n,(1/2:ℝ)≤‖mean U l‖) :
    |(deriv (deriv (fun t=>jointCost β α (V t) (fun e=>linkGeodesic (U e) (A e) t)-
      β*classicalAction α (V t) (fun e=>linkGeodesic (U e) (A e) t))) 0)/β|≤
      ε*∑e : Link 4 (doubleIndex n),‖A e‖^2 := by
  have hβpos : 0<β:=(div_pos (by norm_num) hε).trans_le hβ
  rw [abs_div,abs_of_pos hβpos]
  apply (div_le_iff₀ hβpos).mpr
  have h:=jointCost_second_error_geodesic U V A (mul_nonneg hα hβpos.le) hhalf
  have hm : 0≤∑e : Link 4 (doubleIndex n),‖A e‖^2:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hc : 65536≤ε*β:=by have hh:=(div_le_iff₀ hε).mp hβ;nlinarith
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_right hc hm])


lemma continuous_radialVariance : Continuous radialVariance := by
  have hc : Continuous (fun s : ℝ=>radialSecondMoment s 1):=by
    have h : Continuous (fun p : ℝ × SU2=>scalar p.2^2*Real.exp (p.1*scalar p.2)):=by fun_prop
    have hi:=continuous_parametric_integral_of_continuous (μ:=(volume : Measure SU2))
      (f:=fun s : ℝ=>fun v : SU2=>scalar v^2*Real.exp (s*scalar v)) h
      (s:=Set.univ) isCompact_univ
    simpa only [radialSecondMoment,mul_one,Measure.restrict_univ] using hi
  have hz : Continuous (fun s : ℝ=>radialZ s 1):=by
    have he : (fun s : ℝ=>radialZ s 1)=radialZ 1:=by funext s;simp [radialZ_eq]
    rw [he]
    exact continuous_iff_continuousAt.mpr (fun s=>(hasDerivAt_radialZ 1 s).continuousAt)
  have hm : Continuous (fun s : ℝ=>radialMean s 1):=by
    have he : (fun s : ℝ=>radialMean s 1)=radialMean 1:=by
      funext s
      unfold radialMean radialMoment
      simp [radialZ_eq]
    rw [he]
    exact continuous_iff_continuousAt.mpr (fun s=>(hasDerivAt_radialMean 1 s).continuousAt)
  exact (hc.div hz (fun s=>(radialZ_pos s 1).ne')).sub (hm.pow 2)

lemma contDiff_radialRemainder (s : ℝ) : ContDiff ℝ 2 (radialRemainder s) := by
  have hmean : ContDiff ℝ 1 (radialMean s):=by
    apply contDiff_one_iff_deriv.mpr
    constructor
    · exact fun r=>(hasDerivAt_radialMean_variance s r).differentiableAt
    · have he : deriv (radialMean s)=fun r=>s*radialVariance (s*r):=
        funext (fun r=>(hasDerivAt_radialMean_variance s r).deriv)
      rw [he]
      exact continuous_const.mul (continuous_radialVariance.comp (continuous_const.mul continuous_id))
  have he : deriv (radialRemainder s)=fun r=>s*(radialMean s r-1):=
    funext (fun r=>(hasDerivAt_radialRemainder s r).deriv)
  rw [show (2:ℕ∞ω)=1+1 by rfl,contDiff_succ_iff_deriv]
  refine ⟨fun r=>(hasDerivAt_radialRemainder s r).differentiableAt,?_,?_⟩
  · intro h
    cases h
  · rw [he]
    exact contDiff_const.mul (hmean.sub contDiff_const)

/-- Actual first and second link derivatives, with no assumed geodesic. -/
def fieldJetMass {n : ℕ} (U : ℝ → Field n) (x : ℝ) : ℝ:=
  ∑e : Link 4 n,(‖deriv (fun t=>quaternion (U t e)) x‖^2+
    ‖deriv (deriv (fun t=>quaternion (U t e))) x‖)

def fieldJetAmplitude {n : ℕ} (U : ℝ → Field n) (x : ℝ) (e : Link 4 n) : ℝ:=
  ‖deriv (fun t=>quaternion (U t e)) x‖+Real.sqrt ‖deriv (deriv (fun t=>quaternion (U t e))) x‖

lemma unitCurveJet_fieldJetAmplitude {n : ℕ} (U : ℝ → Field n) (x : ℝ)
    (hU : ∀e,ContDiff ℝ 2 (fun t=>quaternion (U t e))) (e : Link 4 n) :
    UnitCurveJet (fun t=>quaternion (U t e)) x (fieldJetAmplitude U x e) where
  smooth:=hU e
  unit:=fun t=>norm_quaternion _
  nonneg:=add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  speed:=le_add_of_nonneg_right (Real.sqrt_nonneg _)
  acceleration:=by
    have hs:=Real.sq_sqrt (norm_nonneg (deriv (deriv (fun t=>quaternion (U t e))) x))
    unfold fieldJetAmplitude
    nlinarith [norm_nonneg (deriv (fun t=>quaternion (U t e)) x),Real.sqrt_nonneg ‖deriv (deriv (fun t=>quaternion (U t e))) x‖]

lemma mass_fieldJetAmplitude_le {n : ℕ} (U : ℝ → Field n) (x : ℝ) :
    MaxwellAveragedGap.mass (fieldJetAmplitude U x)≤2*fieldJetMass U x := by
  rw [MaxwellAveragedGap.mass,fieldJetMass,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  have hs:=Real.sq_sqrt (norm_nonneg (deriv (deriv (fun t=>quaternion (U t e))) x))
  unfold fieldJetAmplitude
  nlinarith [sq_nonneg (‖deriv (fun t=>quaternion (U t e)) x‖-Real.sqrt ‖deriv (deriv (fun t=>quaternion (U t e))) x‖)]

lemma contDiff_mean_curve {n : ℕ} (U : ℝ → Field (doubleIndex n))
    (hU : ∀e,ContDiff ℝ 2 (fun t=>quaternion (U t e))) (l : Link 4 n) :
    ContDiff ℝ 2 (fun t=>mean (U t) l):=
  contDiff_meanCurve (fun ε t=>quaternion (path (U t) l ε))
    (fun ε=>(unitCurveJet_path U (fieldJetAmplitude U 0) 0
      (unitCurveJet_fieldJetAmplitude U 0 hU) l ε).smooth)

lemma contDiffAt_normalizer_step {n : ℕ} (U : ℝ → Field (doubleIndex n))
    (hU : ∀e,ContDiff ℝ 2 (fun t=>quaternion (U t e))) (s : ℝ) {x : ℝ}
    (hne : ∀l : Link 4 n,mean (U x) l≠0) :
    ContDiffAt ℝ 2 (fun t=>∑l : Link 4 n,radialRemainder s ‖mean (U t) l‖) x := by
  apply ContDiffAt.sum
  intro l _
  exact (contDiff_radialRemainder s).contDiffAt.comp x
    ((contDiff_mean_curve U hU l).contDiffAt.norm ℝ (hne l))

/-- General C² field curves retain their acceleration budget. The
constant 131072 remains independent of volume and kernel parameter. -/
theorem normalizer_step_second_bound_curve {n : ℕ} (U : ℝ → Field (doubleIndex n))
    (hU : ∀e,ContDiff ℝ 2 (fun t=>quaternion (U t e))) {s : ℝ} (hs : 0≤s)
    (hhalf : ∀l : Link 4 n,(1/2:ℝ)≤‖mean (U 0) l‖) :
    |deriv (deriv (fun t=>∑l : Link 4 n,radialRemainder s ‖mean (U t) l‖)) 0|≤
      131072*fieldJetMass U 0 := by
  have h:=normalizer_step_second_bound U (fieldJetAmplitude U 0)
    (unitCurveJet_fieldJetAmplitude U 0 hU) hs hhalf
  exact h.trans (by nlinarith [mass_fieldJetAmplitude_le U 0])

open SU2WilsonAveragedLaplace

/-- Linkwise regularity of every actual field in a finite history. No
alignment or flatness premise is imposed. -/
def SmoothHistoryCurve (n : ℕ) : (j : ℕ) → (ℝ → History n j) → Prop
  | 0,h=>∀e,ContDiff ℝ 2 (fun t=>quaternion (h t e))
  | j+1,h=>(∀e,ContDiff ℝ 2 (fun t=>quaternion ((h t).1 e))) ∧ SmoothHistoryCurve n j (fun t=>(h t).2)

/-- All physical link jets at their actual changing lattice volumes. -/
def historyJetMass (n : ℕ) : (j : ℕ) → (ℝ → History n j) → ℝ
  | 0,h=>fieldJetMass h 0
  | j+1,h=>fieldJetMass (fun t=>(h t).1) 0+historyJetMass n j (fun t=>(h t).2)

/-- Exact normalized-kernel correction along the unchanged Haar history. -/
def historyNormalizerRemainder (n : ℕ) (s : ℝ) : (j : ℕ) → History n j → ℝ
  | 0,h=>∑l : Link 4 n,radialRemainder s ‖mean h l‖
  | j+1,h=>(∑l : Link 4 (scaleIndex n (j+1)),radialRemainder s ‖mean h.1 l‖)+
      historyNormalizerRemainder n s j h.2

/-- No generated prior or intermediate kernel is changed or discarded. -/
theorem historyCost_sub_classical_eq_remainder (n : ℕ) (β α : ℝ) :
    ∀j (V : Field n) (h : History n j),historyCost n j β α (V,h)-β*historyAction n j α (V,h)=
      historyNormalizerRemainder n (α*β) j h := by
  intro j
  induction j with
  | zero=>
    intro V h
    rw [historyCost_zero]
    exact jointCost_sub_classicalAction β α V h
  | succ j ih=>
    intro V h
    rw [historyCost_succ,historyAction_succ]
    have ht:=jointCost_sub_classicalAction β α (finestField n j h.2) h.1
    have hp:=ih V h.2
    change _=(∑l : Link 4 (scaleIndex n (j+1)),radialRemainder (α*β) ‖mean h.1 l‖)+_
    linarith

lemma contDiffAt_historyNormalizerRemainder (n : ℕ) (s : ℝ) :
    ∀j (h : ℝ → History n j),SmoothHistoryCurve n j h → WellCentered n j (h 0) →
      ContDiffAt ℝ 2 (fun t=>historyNormalizerRemainder n s j (h t)) 0 := by
  intro j
  induction j with
  | zero=>
    intro h hh hc
    exact contDiffAt_normalizer_step h hh s (fun l=>norm_ne_zero_iff.mp (ne_of_gt (by linarith [hc l])))
  | succ j ih=>
    intro h hh hc
    have ht:=contDiffAt_normalizer_step (fun t=>(h t).1) hh.1 s
      (fun l=>norm_ne_zero_iff.mp (ne_of_gt (by linarith [hc.1 l])))
    exact ht.add (ih (fun t=>(h t).2) hh.2 hc.2)

lemma deriv_deriv_add_of_contDiffAt {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0) :
    deriv (deriv (fun t=>f t+g t)) 0=deriv (deriv f) 0+deriv (deriv g) 0 := by
  have hfd : ContDiffAt ℝ 1 (deriv f) 0:=hf.derivWithin (by norm_num)
  have hgd : ContDiffAt ℝ 1 (deriv g) 0:=hg.derivWithin (by norm_num)
  have h:=(hfd.differentiableAt (by norm_num)).hasDerivAt.add
    (hgd.differentiableAt (by norm_num)).hasDerivAt
  have he : (deriv (fun t=>f t+g t))=ᶠ[𝓝 (0:ℝ)] (fun t=>deriv f t+deriv g t):=by
    filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with t hft hgt
    exact (((hft.differentiableAt (by norm_num)).hasDerivAt).add
      ((hgt.differentiableAt (by norm_num)).hasDerivAt)).deriv
  exact (h.congr_of_eventuallyEq he).deriv

/-- Uniform coefficient before volume and every finite depth. The budget
still contains the actual jets at all eliminated levels. It is not a bound
on a depth-independent rescaled coordinate norm. -/
theorem historyNormalizerRemainder_second_bound (n : ℕ) {s : ℝ} (hs : 0≤s) :
    ∀j (h : ℝ → History n j),SmoothHistoryCurve n j h → WellCentered n j (h 0) →
      |deriv (deriv (fun t=>historyNormalizerRemainder n s j (h t))) 0|≤131072*historyJetMass n j h := by
  intro j
  induction j with
  | zero=>
    intro h hh hc
    exact normalizer_step_second_bound_curve h hh hs hc
  | succ j ih=>
    intro h hh hc
    have h1:=normalizer_step_second_bound_curve (fun t=>(h t).1) hh.1 hs hc.1
    have h2:=ih (fun t=>(h t).2) hh.2 hc.2
    have hc1:=contDiffAt_normalizer_step (fun t=>(h t).1) hh.1 s
      (fun l=>norm_ne_zero_iff.mp (ne_of_gt (by linarith [hc.1 l])))
    have hc2:=contDiffAt_historyNormalizerRemainder n s j (fun t=>(h t).2) hh.2 hc.2
    rw [show (fun t=>historyNormalizerRemainder n s (j+1) (h t))=
      (fun t=>(∑l : Link 4 (scaleIndex n (j+1)),radialRemainder s ‖mean (h t).1 l‖)+
        historyNormalizerRemainder n s j (h t).2) by rfl,
      deriv_deriv_add_of_contDiffAt hc1 hc2]
    exact (abs_add_le _ _).trans (by dsimp only [historyJetMass];linarith)

/-- Nonlinear normalization error for the actual full Wilson history,
including every field-dependent kernel normalizer and generated prior. -/
theorem historyCost_second_error (n : ℕ) {α β : ℝ} (hs : 0≤α*β) (j : ℕ)
    (V : ℝ → Field n) (h : ℝ → History n j) (hh : SmoothHistoryCurve n j h)
    (hc : WellCentered n j (h 0)) :
    |deriv (deriv (fun t=>historyCost n j β α (V t,h t)-β*historyAction n j α (V t,h t))) 0|≤
      131072*historyJetMass n j h := by
  have he : (fun t=>historyCost n j β α (V t,h t)-β*historyAction n j α (V t,h t))=
      (fun t=>historyNormalizerRemainder n (α*β) j (h t)):=
    funext (fun t=>historyCost_sub_classical_eq_remainder n β α j (V t) (h t))
  rw [he]
  exact historyNormalizerRemainder_second_bound n hs j h hh hc


lemma historyJetMass_nonneg (n : ℕ) : ∀j (h : ℝ → History n j),0≤historyJetMass n j h := by
  intro j
  induction j with
  | zero=>intro h;exact Finset.sum_nonneg (fun _ _=>add_nonneg (sq_nonneg _) (norm_nonneg _))
  | succ j ih=>
    intro h
    exact add_nonneg (Finset.sum_nonneg (fun _ _=>add_nonneg (sq_nonneg _) (norm_nonneg _)))
      (ih (fun t=>(h t).2))

/-- The beta threshold precedes all volumes and finite depths. The complete
physical history jet budget is kept, rather than replaced by a depth-free
norm without a proved comparison. -/
theorem historyCost_second_error_small {ε α β : ℝ} (hε : 0<ε) (hα : 0≤α)
    (hβ : 131072/ε≤β) (n j : ℕ) (V : ℝ → Field n) (h : ℝ → History n j)
    (hh : SmoothHistoryCurve n j h) (hc : WellCentered n j (h 0)) :
    |(deriv (deriv (fun t=>historyCost n j β α (V t,h t)-β*historyAction n j α (V t,h t))) 0)/β|≤
      ε*historyJetMass n j h := by
  have hβpos : 0<β:=(div_pos (by norm_num) hε).trans_le hβ
  rw [abs_div,abs_of_pos hβpos]
  apply (div_le_iff₀ hβpos).mpr
  have hbound:=historyCost_second_error n (mul_nonneg hα hβpos.le) j V h hh hc
  have hcβ : 131072≤ε*β:=by have ht:=(div_le_iff₀ hε).mp hβ;nlinarith
  exact hbound.trans (by nlinarith [mul_le_mul_of_nonneg_right hcβ (historyJetMass_nonneg n j h)])

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedNormalizerHessian
