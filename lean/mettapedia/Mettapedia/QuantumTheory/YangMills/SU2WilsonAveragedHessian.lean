import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLaplace
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedLinearization
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The full normalized averaged-kernel Hessian

At the trivial background the actual ordered SU(2) path kernel has second
variation `s * ‖b - Qa A‖² + s * (1 - c_s) * pathVariance A`.
The radial Haar mean `c_s` and every field-dependent normalizer are explicit.
The variance correction is nonnegative for nonnegative s, and its coefficient
is at most eight by the exact one-link Ward estimate.

For the complete relative joint cost, the Wilson second variation is the
counting-sum Maxwell form with coefficient beta. The resulting quotient gap
is `beta * min(1,alpha) / 40960`, before volume and fine field. Its difference
from beta times the classical tangent action is between zero and `8192 * E`.
All constants are independent of volume. The Taylor coefficient itself is
one half of the second derivative.

These statements concern the trivial fine/coarse background. They do not
assert nonlinear convexity on a chart, stability at nontrivial backgrounds,
a uniform history barrier or spatial covariance estimates.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory
open scoped Quaternion InnerProductSpace Topology
namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHessian
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open SU2WilsonBlockIntegration.Thermal
local instance quaternionRealStarModule : StarModule ℝ ℍ where
  star_smul r q := by simpa only [star_trivial] using Quaternion.star_smul r q

/-! ## Second variations of quaternion curves -/

lemma unit_curve_accel {f : ℝ → ℍ} (hf : ContDiff ℝ 2 f)
    (hunit : ∀ t, ‖f t‖ = 1) (h0 : f 0 = 1) :
    (deriv (deriv f) 0).re = -‖deriv f 0‖^2 := by
  have hd (t : ℝ) : HasDerivAt f (deriv f t) t :=
    (hf.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hdd : HasDerivAt (deriv f) (deriv (deriv f) 0) 0 :=
    hf.differentiable_deriv_two.differentiableAt.hasDerivAt
  have horth (t : ℝ) : ⟪f t, deriv f t⟫_ℝ = 0 := by
    have h := (hd t).norm_sq
    have he : (fun x => ‖f x‖^2) = (fun _ : ℝ => (1 : ℝ)) := by
      funext x
      rw [hunit x]
      norm_num
    rw [he] at h
    have hu := h.unique (hasDerivAt_const t (1:ℝ))
    linarith
  have h := (hd 0).inner ℝ hdd
  simp only [horth] at h
  have hu := h.unique (hasDerivAt_const 0 (0:ℝ))
  rw [h0,real_inner_self_eq_norm_sq] at hu
  have he (q : ℍ) : ⟪(1:ℍ),q⟫_ℝ=q.re := by simp [Quaternion.inner_def]
  rw [he] at hu
  linarith
lemma inner_one (q : ℍ) : ⟪(1:ℍ),q⟫_ℝ = q.re := by simp [Quaternion.inner_def]

lemma inner_right_one (q : ℍ) : ⟪q,(1:ℍ)⟫_ℝ = q.re := by
  rw [real_inner_comm,inner_one]

lemma hasDerivAt_norm {f : ℝ → ℍ} {d : ℍ} {t : ℝ}
    (hf : HasDerivAt f d t) (h : f t ≠ 0) :
    HasDerivAt (fun x => ‖f x‖) (⟪f t,d⟫_ℝ / ‖f t‖) t := by
  have hh : ‖f t‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h)
  have hd := hf.norm_sq.sqrt hh
  simpa only [Real.sqrt_sq (norm_nonneg _),mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)] using hd

lemma hasDerivAt_deriv_norm {f : ℝ → ℍ} (hf : ContDiff ℝ 2 f)
    (h0 : f 0 = 1) (hpure : (deriv f 0).re = 0) :
    HasDerivAt (deriv (fun x => ‖f x‖))
      (‖deriv f 0‖^2 + (deriv (deriv f) 0).re) 0 := by
  have hd (t : ℝ) : HasDerivAt f (deriv f t) t :=
    (hf.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hdd := hf.differentiable_deriv_two.differentiableAt.hasDerivAt (x := (0:ℝ))
  have hz : f 0 ≠ 0 := by rw [h0]; exact one_ne_zero
  have hnorm := hasDerivAt_norm (hd 0) hz
  simp only [h0,inner_one,hpure,norm_one,zero_div] at hnorm
  have hin := (hd 0).inner ℝ hdd
  have hh := hin.div hnorm (show ‖f 0‖≠0 by rw [h0,norm_one];norm_num)
  simp only [h0,inner_one,hpure,norm_one,real_inner_self_eq_norm_sq,mul_one,mul_zero,
    sub_zero,one_pow,div_one] at hh
  rw [add_comm (deriv (deriv f) 0).re] at hh
  with_reducible_and_instances apply hh.congr_of_eventuallyEq
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), f t ≠ 0 :=
    hf.continuous.continuousAt.eventually_ne hz
  filter_upwards [hnear] with t ht
  exact (hasDerivAt_norm (hd t) ht).deriv

/-! ## The radial normalizer and its thermal mean -/

def radialZ (s r : ℝ) : ℝ := Z s (r • (1:ℍ))
def radialMoment (s r : ℝ) : ℝ :=
  ∫ v : SU2, scalar v * Real.exp (s*r*scalar v)
def radialSecondMoment (s r : ℝ) : ℝ :=
  ∫ v : SU2, scalar v^2 * Real.exp (s*r*scalar v)

lemma radialZ_eq (s r : ℝ) : radialZ s r = ∫ v : SU2, Real.exp (s*r*scalar v) := by
  have hp (v : SU2) : ⟪quaternion v,(1:ℍ)⟫_ℝ = scalar v := by
    rw [real_inner_comm,inner_one,scalar_eq_quaternion_re]
  simp only [radialZ,Z,weight,ContinuousMap.coe_mk,pairing,inner_smul_right,hp]
  congr 1
  funext v
  congr 1
  ring

lemma hasDerivAt_radialZ (s r : ℝ) :
    HasDerivAt (radialZ s) (s*radialMoment s r) r := by
  have hd (t : ℝ) (v : SU2) : HasDerivAt
      (fun x : ℝ => Real.exp (s*x*scalar v))
      (s*scalar v*Real.exp (s*t*scalar v)) t := by
    simpa [id_eq,mul_comm,mul_left_comm,mul_assoc] using
      (((hasDerivAt_id t).const_mul s).mul_const (scalar v)).exp
  have hi := Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous
    (volume : Measure SU2) (fun t v => Real.exp (s*t*scalar v))
    (fun t v => s*scalar v*Real.exp (s*t*scalar v))
    (by fun_prop) (by fun_prop) hd r
  simp only [mul_assoc,integral_const_mul] at hi
  have he : radialZ s = (fun x : ℝ => ∫ v : SU2, Real.exp (s*x*scalar v)) :=
    funext (radialZ_eq s)
  rw [he]
  simpa only [radialMoment,mul_assoc] using hi

lemma hasDerivAt_radialMoment (s r : ℝ) :
    HasDerivAt (radialMoment s) (s*radialSecondMoment s r) r := by
  have hd (t : ℝ) (v : SU2) : HasDerivAt
      (fun x : ℝ => scalar v*Real.exp (s*x*scalar v))
      (s*(scalar v^2*Real.exp (s*t*scalar v))) t := by
    simpa [id_eq,mul_comm,mul_left_comm,mul_assoc,pow_two] using
      ((((hasDerivAt_id t).const_mul s).mul_const (scalar v)).exp).const_mul (scalar v)
  have hi := Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous
    (volume : Measure SU2) (fun t v => scalar v*Real.exp (s*t*scalar v))
    (fun t v => s*(scalar v^2*Real.exp (s*t*scalar v)))
    (by fun_prop) (by fun_prop) hd r
  change HasDerivAt (fun t : ℝ => ∫ v : SU2, scalar v*Real.exp (s*t*scalar v)) _ r
  simpa only [integral_const_mul,radialSecondMoment] using hi

def radialMean (s r : ℝ) : ℝ := radialMoment s r / radialZ s r

lemma radialZ_pos (s r : ℝ) : 0 < radialZ s r := Z_pos s _

lemma hasDerivAt_radialMean (s r : ℝ) :
    HasDerivAt (radialMean s)
      ((s*radialSecondMoment s r*radialZ s r-radialMoment s r*(s*radialMoment s r)) /
        (radialZ s r)^2) r := by
  exact (hasDerivAt_radialMoment s r).div (hasDerivAt_radialZ s r) (radialZ_pos s r).ne'

lemma hasDerivAt_log_radialZ (s r : ℝ) :
    HasDerivAt (fun x : ℝ => Real.log (radialZ s x)) (s*radialMean s r) r := by
  convert (hasDerivAt_radialZ s r).log (radialZ_pos s r).ne' using 1
  simp only [radialMean]
  ring

lemma radialMean_le_one (s r : ℝ) : radialMean s r ≤ 1 := by
  have hscalar (v : SU2) : scalar v ≤ 1 := by
    have h := (SU2WilsonBlockIntegration.potential_bounds v).1
    rw [potential_eq] at h
    linarith
  apply (div_le_one (radialZ_pos s r)).mpr
  rw [radialZ_eq]
  exact integral_mono
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop))
    (fun v => by nlinarith [mul_le_mul_of_nonneg_right (hscalar v) (Real.exp_pos (s*r*scalar v)).le])

lemma hasDerivAt_deriv_logZ {f : ℝ → ℍ} (hf : ContDiff ℝ 2 f)
    (h0 : f 0 = 1) (hpure : (deriv f 0).re = 0) (s : ℝ) :
    HasDerivAt (deriv (fun t => Real.log (Z s (f t))))
      (s*radialMean s 1*(‖deriv f 0‖^2+(deriv (deriv f) 0).re)) 0 := by
  have hd (t : ℝ) : HasDerivAt f (deriv f t) t :=
    (hf.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hz : f 0 ≠ 0 := by rw [h0];exact one_ne_zero
  have hn := hasDerivAt_norm (hd 0) hz
  simp only [h0,inner_one,hpure,norm_one,zero_div] at hn
  have hn2 := hasDerivAt_deriv_norm hf h0 hpure
  have hc := ((hasDerivAt_radialMean s ‖f 0‖).comp 0 (h := fun x => ‖f x‖) hn).const_mul s
  have hh := hc.mul hn2
  have hdn : deriv (fun x => ‖f x‖) 0 = 0 := hn.deriv
  simp only [Function.comp_apply,h0,norm_one,mul_zero,hdn,zero_add] at hh
  with_reducible_and_instances apply hh.congr_of_eventuallyEq
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), f t ≠ 0 := hf.continuous.continuousAt.eventually_ne hz
  filter_upwards [hnear] with t ht
  have hnt := ((hd t).differentiableAt.norm ℝ ht).hasDerivAt
  have hlog := (hasDerivAt_log_radialZ s ‖f t‖).comp t (h := fun x => ‖f x‖) hnt
  have he : (fun x => Real.log (Z s (f x))) =
      (fun x => Real.log (radialZ s ‖f x‖)) := by
    funext x
    rw [SU2WilsonAveragedClassical.Z_eq_radial]
    rfl
  rw [he]
  exact hlog.deriv

/-! ## Finite ordered-path means -/

open Finset
abbrev PathIndex := MaxwellAveragedBlock.Cell 4

def meanCurve (P : PathIndex → ℝ → ℍ) (t : ℝ) : ℍ := (1/16:ℝ) • ∑ ε, P ε t

def squareMean (p : PathIndex → ℍ) : ℝ := (1/16:ℝ) * ∑ ε, ‖p ε‖^2

lemma meanCurve_zero (P : PathIndex → ℝ → ℍ) (h0 : ∀ ε, P ε 0 = 1) : meanCurve P 0 = 1 := by
  simp only [meanCurve,h0,sum_const,card_univ,nsmul_eq_mul]
  apply Quaternion.ext <;>
    norm_num [MaxwellAveragedBlock.Cell,Fintype.card_fun,Fintype.card_fin,
      QuaternionAlgebra.re_ofNat,QuaternionAlgebra.imI_ofNat,
      QuaternionAlgebra.imJ_ofNat,QuaternionAlgebra.imK_ofNat]

lemma contDiff_meanCurve (P : PathIndex → ℝ → ℍ) (hP : ∀ ε, ContDiff ℝ 2 (P ε)) :
    ContDiff ℝ 2 (meanCurve P) :=
  (ContDiff.sum (fun ε (_ : ε ∈ (univ : Finset PathIndex)) => hP ε)).const_smul (1/16:ℝ)

lemma deriv_meanCurve (P : PathIndex → ℝ → ℍ) (hP : ∀ ε, Differentiable ℝ (P ε)) (t : ℝ) :
    deriv (meanCurve P) t = (1/16:ℝ) • ∑ ε, deriv (P ε) t := by
  exact ((HasDerivAt.fun_sum (fun ε (_ : ε ∈ (univ : Finset PathIndex)) =>
    (hP ε).differentiableAt.hasDerivAt)).const_smul (1/16:ℝ)).deriv

lemma deriv_deriv_meanCurve (P : PathIndex → ℝ → ℍ) (hP : ∀ ε, ContDiff ℝ 2 (P ε)) (t : ℝ) :
    deriv (deriv (meanCurve P)) t = (1/16:ℝ) • ∑ ε, deriv (deriv (P ε)) t := by
  have he : deriv (meanCurve P) = meanCurve (fun ε => deriv (P ε)) :=
    funext (deriv_meanCurve P (fun ε => (hP ε).differentiable (by norm_num)))
  rw [he]
  exact deriv_meanCurve _ (fun ε => (hP ε).differentiable_deriv_two) t

lemma unit_curve_tangent_re {f : ℝ → ℍ} (hf : Differentiable ℝ f)
    (hunit : ∀ t, ‖f t‖ = 1) (h0 : f 0 = 1) : (deriv f 0).re = 0 := by
  have h := (hf.differentiableAt.hasDerivAt (x := (0:ℝ))).norm_sq
  have he : (fun x => ‖f x‖^2) = (fun _ : ℝ => (1 : ℝ)) := by
    funext x
    rw [hunit x]
    norm_num
  rw [he] at h
  have hu := h.unique (hasDerivAt_const 0 (1:ℝ))
  rw [h0,inner_one] at hu
  linarith

lemma meanCurve_tangent_re (P : PathIndex → ℝ → ℍ) (hP : ∀ ε, ContDiff ℝ 2 (P ε))
    (hunit : ∀ ε t, ‖P ε t‖ = 1) (h0 : ∀ ε, P ε 0 = 1) :
    (deriv (meanCurve P) 0).re = 0 := by
  rw [deriv_meanCurve _ (fun ε => (hP ε).differentiable (by norm_num))]
  change realCLM ((1/16:ℝ) • ∑ ε, deriv (P ε) 0) = 0
  rw [map_smul,map_sum]
  simp only [realCLM_apply,unit_curve_tangent_re ((hP _).differentiable (by norm_num)) (hunit _) (h0 _),
    sum_const_zero,smul_zero]

lemma meanCurve_accel_re (P : PathIndex → ℝ → ℍ) (hP : ∀ ε, ContDiff ℝ 2 (P ε))
    (hunit : ∀ ε t, ‖P ε t‖ = 1) (h0 : ∀ ε, P ε 0 = 1) :
    (deriv (deriv (meanCurve P)) 0).re = -squareMean (fun ε => deriv (P ε) 0) := by
  rw [deriv_deriv_meanCurve _ hP]
  change realCLM ((1/16:ℝ) • ∑ ε, deriv (deriv (P ε)) 0) = _
  rw [map_smul,map_sum]
  simp only [realCLM_apply,unit_curve_accel (hP _) (hunit _) (h0 _),
    sum_neg_distrib,smul_eq_mul,squareMean]
  ring

/-! ## The exact single-link normalized Hessian -/

lemma hasDerivAt_deriv_inner {f g : ℝ → ℍ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    HasDerivAt (deriv (fun t => ⟪f t,g t⟫_ℝ))
      (⟪f 0,deriv (deriv g) 0⟫_ℝ + 2*⟪deriv f 0,deriv g 0⟫_ℝ +
        ⟪deriv (deriv f) 0,g 0⟫_ℝ) 0 := by
  have hdf (t : ℝ) := (hf.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := t)
  have hdg (t : ℝ) := (hg.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := t)
  have hddf := hf.differentiable_deriv_two.differentiableAt.hasDerivAt (x := (0:ℝ))
  have hddg := hg.differentiable_deriv_two.differentiableAt.hasDerivAt (x := (0:ℝ))
  have he : deriv (fun t => ⟪f t,g t⟫_ℝ) =
      (fun t => ⟪f t,deriv g t⟫_ℝ + ⟪deriv f t,g t⟫_ℝ) :=
    funext (fun t => ((hdf t).inner ℝ (hdg t)).deriv)
  rw [he]
  convert! ((hdf 0).inner ℝ hddg).add (hddf.inner ℝ (hdg 0)) using 1 <;> try rfl
  ring

lemma negLogRho_eq (s : ℝ) (v : SU2) (q : ℍ) :
    -Real.log (rho s q v) = -s*⟪quaternion v,q⟫_ℝ + Real.log (Z s q) := by
  rw [rho,Real.log_div (weight_pos s q v).ne' (Z_pos s q).ne']
  simp only [weight,ContinuousMap.coe_mk,Real.log_exp,pairing]
  ring

lemma differentiableAt_logZ (s : ℝ) (f : ℝ → ℍ) (t : ℝ)
    (hf : DifferentiableAt ℝ f t) (hne : f t ≠ 0) :
    DifferentiableAt ℝ (fun x => Real.log (Z s (f x))) t := by
  have he : (fun x => Real.log (Z s (f x))) =
      (fun x => Real.log (radialZ s ‖f x‖)) := by
    funext x
    rw [SU2WilsonAveragedClassical.Z_eq_radial]
    rfl
  rw [he]
  simpa only [Function.comp_def] using
    (hasDerivAt_log_radialZ s ‖f t‖).differentiableAt.comp t (hf.norm ℝ hne)

lemma hasDerivAt_deriv_negLogRho {v : ℝ → SU2} {f : ℝ → ℍ}
    (hv : ContDiff ℝ 2 (fun t => quaternion (v t))) (hf : ContDiff ℝ 2 f)
    (hv0 : v 0 = 1) (h0 : f 0 = 1) (hpure : (deriv f 0).re = 0) (s : ℝ) :
    HasDerivAt (deriv (fun t => -Real.log (rho s (f t) (v t))))
      (-s*(-‖deriv (fun t => quaternion (v t)) 0‖^2 +
        2*⟪deriv (fun t => quaternion (v t)) 0,deriv f 0⟫_ℝ + (deriv (deriv f) 0).re) +
        s*radialMean s 1*(‖deriv f 0‖^2+(deriv (deriv f) 0).re)) 0 := by
  have hvone : quaternion (v 0) = 1 := by rw [hv0,quaternion_one]
  have hvacc := unit_curve_accel hv (fun t => norm_quaternion (v t)) hvone
  have hpair := hasDerivAt_deriv_inner hv hf
  simp only [hvone,h0,inner_one,inner_right_one,hvacc] at hpair
  rw [add_comm (deriv (deriv f) 0).re] at hpair
  have hz := hasDerivAt_deriv_logZ hf h0 hpure s
  have hh := (hpair.const_mul (-s)).add hz
  have heq : deriv (fun t => -Real.log (rho s (f t) (v t))) =ᶠ[𝓝 (0:ℝ)]
      (fun t => -s*deriv (fun x => ⟪quaternion (v x),f x⟫_ℝ) t +
        deriv (fun x => Real.log (Z s (f x))) t) := by
    have hn : f 0 ≠ 0 := by rw [h0];exact one_ne_zero
    have hnear : ∀ᶠ t in 𝓝 (0:ℝ), f t ≠ 0 := hf.continuous.continuousAt.eventually_ne hn
    filter_upwards [hnear] with t ht
    have hdf := (hf.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := t)
    have hdv := (hv.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := t)
    have hlogDiff := differentiableAt_logZ s f t hdf.differentiableAt ht
    have hp := (hdv.inner ℝ hdf).differentiableAt
    have hfunc : (fun x => -Real.log (rho s (f x) (v x))) =
        (fun x => -s*⟪quaternion (v x),f x⟫_ℝ + Real.log (Z s (f x))) :=
      funext (fun x => negLogRho_eq s (v x) (f x))
    rw [hfunc,deriv_fun_add (hp.const_mul (-s)) hlogDiff,deriv_const_mul_field]
  convert! hh.congr_of_eventuallyEq heq using 1
  ring

lemma variance_nonneg (p : PathIndex → ℍ) :
    0 ≤ squareMean p - ‖(1/16:ℝ) • ∑ ε, p ε‖^2 := by
  have hs := sum_mul_sq_le_sq_mul_sq (univ : Finset PathIndex) (fun _ => (1:ℝ)) (fun ε => ‖p ε‖)
  norm_num [PathIndex,MaxwellAveragedBlock.Cell,Fintype.card_fun,Fintype.card_fin] at hs
  have hn := norm_sum_le (univ : Finset PathIndex) p
  have hsq : ‖∑ ε, p ε‖^2 ≤ (∑ ε, ‖p ε‖)^2 := by
    gcongr
  rw [norm_smul]
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/16)]
  unfold squareMean
  nlinarith

/-- The full single-link normalized-kernel Hessian includes its path variance. -/
theorem mean_kernel_hessian (P : PathIndex → ℝ → ℍ) (hP : ∀ ε, ContDiff ℝ 2 (P ε))
    (hunit : ∀ ε t, ‖P ε t‖ = 1) (hP0 : ∀ ε, P ε 0 = 1)
    (v : ℝ → SU2) (hv : ContDiff ℝ 2 (fun t => quaternion (v t)))
    (hv0 : v 0 = 1) (s : ℝ) :
    HasDerivAt (deriv (fun t => -Real.log (rho s (meanCurve P t) (v t))))
      (s*‖deriv (fun t => quaternion (v t)) 0-deriv (meanCurve P) 0‖^2 +
        s*(1-radialMean s 1)*(squareMean (fun ε => deriv (P ε) 0)-‖deriv (meanCurve P) 0‖^2)) 0 := by
  have h := hasDerivAt_deriv_negLogRho hv (contDiff_meanCurve P hP) hv0
    (meanCurve_zero P hP0) (meanCurve_tangent_re P hP hunit hP0) s
  rw [meanCurve_accel_re P hP hunit hP0] at h
  convert! h using 1
  rw [norm_sub_sq_real]
  ring

/-! ## Actual Wilson paths and their tangents -/

open StrongCouplingCrossing WilsonDyadicGeometry SU2WilsonAveragedPaths

lemma contDiff_expChart (a : Vector) :
    ContDiff ℝ 2 (fun t : ℝ => quaternion (expChart (t • a))) := by
  have he : ContDiff ℝ 2 (NormedSpace.exp : ℍ → ℍ) :=
    contDiff_iff_contDiffAt.mpr (fun q => (NormedSpace.exp_analytic (𝕂 := ℝ) q).contDiffAt)
  have hi : ContDiff ℝ 2 (fun t : ℝ => t • imaginary a) := contDiff_id.smul_const _
  simpa only [quaternion_expChart,map_smul,Function.comp_def] using he.comp hi

lemma contDiff_walk {n : ℕ} (U : ℝ → Link 4 n → SU2)
    (hU : ∀ e, ContDiff ℝ 2 (fun t => quaternion (U t e)))
    (x : Site 4 n) (ds : List (Fin 4)) :
    ContDiff ℝ 2 (fun t => quaternion (walk (U t) x ds)) := by
  induction ds generalizing x with
  | nil => simpa only [walk,quaternion_one] using (contDiff_const (c := (1:ℍ)))
  | cons μ ds ih =>
    simpa only [walk,quaternion_mul] using (hU (x,μ)).mul (ih (x+step μ))

lemma contDiff_path {n : ℕ} (U : ℝ → Link 4 (doubleIndex n) → SU2)
    (hU : ∀ e, ContDiff ℝ 2 (fun t => quaternion (U t e)))
    (l : Link 4 n) (ε : PathIndex) :
    ContDiff ℝ 2 (fun t => quaternion (path (U t) l ε)) := by
  have hc (x : Site 4 n) : ContDiff ℝ 2 (fun t => quaternion (connector (U t) x ε)) :=
    contDiff_walk U hU _ _
  have hs : ContDiff ℝ 2 (fun t => star (quaternion (connector (U t) (l.1+step l.2) ε))) :=
    (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (hc (l.1+step l.2))
  simpa only [path,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star] using
    (((hc l.1).mul (hU (MaxwellAveragedBlock.cellPoint l.1 ε,l.2))).mul
      (hU (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2))).mul hs

lemma hasDerivAt_expChart (a : Vector) :
    HasDerivAt (fun t : ℝ => quaternion (expChart (t • a))) (imaginary a) 0 := by
  have h := hasDerivAt_exp_smul_const (imaginary a) (0:ℝ)
  simpa only [quaternion_expChart,map_smul,zero_smul,NormedSpace.exp_zero,one_mul] using h

lemma imaginary_star (a : Vector) : star (imaginary a) = -imaginary a := by
  change star (⟨0,a 2,a 1,a 0⟩:ℍ) = -(⟨0,a 2,a 1,a 0⟩:ℍ)
  apply Quaternion.ext <;> simp

lemma deriv_path_expChart {n : ℕ} (A : Link 4 (doubleIndex n) → Vector)
    (l : Link 4 n) (ε : PathIndex) :
    deriv (fun t : ℝ => quaternion (path (fun e => expChart (t • A e)) l ε)) 0 =
      imaginary (SU2WilsonAveragedLinearization.pathSum A l ε) := by
  have h := SU2WilsonAveragedLinearization.hasDerivAt_path
    (fun t e => expChart (t • A e)) (fun e => imaginary (A e))
    (fun e => by simp) (fun e => hasDerivAt_expChart (A e)) (fun e => imaginary_star (A e)) l ε
  exact h.deriv.trans (SU2WilsonAveragedLinearization.pathSum_map imaginary.toAddMonoidHom A l ε)

def pathVariance {n : ℕ} (A : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) : ℝ :=
  (1/16:ℝ)*∑ ε : PathIndex, ‖SU2WilsonAveragedLinearization.pathSum A l ε‖^2 -
    ‖SU2WilsonAveragedLinearization.colorBlock A l‖^2

lemma imaginary_colorBlock {n : ℕ} (A : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) :
    imaginary (SU2WilsonAveragedLinearization.colorBlock A l) =
      (1/16:ℝ) • ∑ ε : PathIndex, imaginary (SU2WilsonAveragedLinearization.pathSum A l ε) := by
  rw [SU2WilsonAveragedLinearization.colorBlock,map_smul,map_sum]

lemma pathVariance_nonneg {n : ℕ} (A : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) :
    0 ≤ pathVariance A l := by
  have h := variance_nonneg (fun ε => imaginary (SU2WilsonAveragedLinearization.pathSum A l ε))
  rw [←imaginary_colorBlock] at h
  simpa only [squareMean,norm_imaginary,pathVariance] using h

lemma quaternion_path_zero {n : ℕ} (A : Link 4 (doubleIndex n) → Vector)
    (l : Link 4 n) (ε : PathIndex) :
    quaternion (path (fun e => expChart ((0:ℝ) • A e)) l ε) = 1 := by
  simp only [zero_smul,expChart_zero]
  change quaternion (path (1 : Link 4 (doubleIndex n) → SU2) l ε) = 1
  simp only [path,connector,SU2WilsonAveragedLinearization.walk_one,
    Pi.one_apply,mul_one,inv_one,quaternion_one]

/-- The complete finite-s Hessian for the actual ordered sixteen paths. -/
theorem actual_kernel_hessian {n : ℕ} (A : Link 4 (doubleIndex n) → Vector)
    (b : Vector) (l : Link 4 n) (s : ℝ) :
    HasDerivAt (deriv (fun t : ℝ => -Real.log
      (rho s (mean (fun e => expChart (t • A e)) l) (expChart (t • b)))))
      (s*‖b-SU2WilsonAveragedLinearization.colorBlock A l‖^2 +
        s*(1-radialMean s 1)*pathVariance A l) 0 := by
  let P (ε : PathIndex) (t : ℝ) := quaternion (path (fun e => expChart (t • A e)) l ε)
  have hp (ε : PathIndex) : ContDiff ℝ 2 (P ε) :=
    contDiff_path (fun t e => expChart (t • A e)) (fun e => contDiff_expChart (A e)) l ε
  have hp0 (ε : PathIndex) : P ε 0 = 1 := quaternion_path_zero A l ε
  have h := mean_kernel_hessian P hp (fun ε t => norm_quaternion _) hp0
    (fun t => expChart (t • b)) (contDiff_expChart b) (by simp) s
  have hm : meanCurve P = (fun t : ℝ => mean (fun e => expChart (t • A e)) l) := by
    rfl
  rw [hm,(hasDerivAt_expChart b).deriv,
    (SU2WilsonAveragedLinearization.hasDerivAt_mean_expChart A l).deriv] at h
  dsimp only [P] at h
  simpa only [squareMean,deriv_path_expChart,←map_sub,norm_imaginary,pathVariance] using h

/-- Omitting the normalizer variance underestimates the Hessian for s≥0. -/
theorem actual_kernel_hessian_lower {n : ℕ} (A : Link 4 (doubleIndex n) → Vector)
    (b : Vector) (l : Link 4 n) {s : ℝ} (hs : 0 ≤ s) :
    s*‖b-SU2WilsonAveragedLinearization.colorBlock A l‖^2 ≤
      deriv (deriv (fun t : ℝ => -Real.log
        (rho s (mean (fun e => expChart (t • A e)) l) (expChart (t • b))))) 0 := by
  rw [(actual_kernel_hessian A b l s).deriv]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hs
    (sub_nonneg.mpr (radialMean_le_one s 1))) (pathVariance_nonneg A l))

/-! ## The Wilson action and the complete joint cost -/

lemma contDiff_potential (v : ℝ → SU2) (hv : ContDiff ℝ 2 (fun t => quaternion (v t))) :
    ContDiff ℝ 2 (fun t => SU2WilsonBlockIntegration.potential (v t)) := by
  have he : (fun t => SU2WilsonBlockIntegration.potential (v t)) =
      (fun t => 1-realCLM (quaternion (v t))) := by
    funext t
    rw [potential_eq,scalar_eq_quaternion_re,realCLM_apply]
  rw [he]
  exact contDiff_const.sub (realCLM.contDiff.comp hv)

lemma potential_hessian (v : ℝ → SU2) (hv : ContDiff ℝ 2 (fun t => quaternion (v t)))
    (hv0 : v 0 = 1) :
    HasDerivAt (deriv (fun t => SU2WilsonBlockIntegration.potential (v t)))
      (‖deriv (fun t => quaternion (v t)) 0‖^2) 0 := by
  have hd (t : ℝ) := (hv.differentiable (by norm_num)).differentiableAt.hasDerivAt (x := t)
  have he : deriv (fun t => SU2WilsonBlockIntegration.potential (v t)) =
      (fun t => -realCLM (deriv (fun x => quaternion (v x)) t)) := by
    funext t
    have h := (realCLM.hasFDerivAt.comp_hasDerivAt t (hd t)).const_sub 1
    have heq : (fun x => SU2WilsonBlockIntegration.potential (v x)) =
        (fun x => 1-realCLM (quaternion (v x))) := by
      funext x
      rw [potential_eq,scalar_eq_quaternion_re,realCLM_apply]
    rw [heq]
    exact h.deriv
  rw [he]
  have hdd := hv.differentiable_deriv_two.differentiableAt.hasDerivAt (x := (0:ℝ))
  have h := (realCLM.hasFDerivAt.comp_hasDerivAt 0 hdd).neg
  have hacc := unit_curve_accel hv (fun t => norm_quaternion (v t))
    (show quaternion (v 0) = 1 by rw [hv0,quaternion_one])
  simpa only [Function.comp_def,Pi.neg_def,Pi.neg_apply,realCLM_apply,hacc,neg_neg] using h

lemma contDiff_holonomy {n : ℕ} (A : Link 4 n → Vector) (p : Plaquette 4 n) :
    ContDiff ℝ 2 (fun t : ℝ => quaternion
      (holonomy (fun i => expChart (t • A (linkAt p i))))) := by
  have hs (i : Fin 4) : ContDiff ℝ 2
      (fun t : ℝ => star (quaternion (expChart (t • A (linkAt p i))))) :=
    (starL' ℝ : ℍ ≃L[ℝ] ℍ).contDiff.comp (contDiff_expChart _)
  simpa only [holonomy,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star] using
    (((contDiff_expChart (A (linkAt p 0))).mul (contDiff_expChart (A (linkAt p 1)))).mul
      (hs 2)).mul (hs 3)

lemma deriv_holonomy {n : ℕ} (A : Link 4 n → Vector) (p : Plaquette 4 n) :
    deriv (fun t : ℝ => quaternion (holonomy (fun i => expChart (t • A (linkAt p i))))) 0 =
      imaginary (WilsonMaxwellBlock.curl A p) := by
  have h := ((((hasDerivAt_expChart (A (linkAt p 0))).mul
    (hasDerivAt_expChart (A (linkAt p 1)))).mul (hasDerivAt_expChart (A (linkAt p 2))).star).mul
      (hasDerivAt_expChart (A (linkAt p 3))).star)
  simp only [Pi.mul_apply,zero_smul,expChart_zero,quaternion_one,star_one,one_mul,mul_one,
    imaginary_star] at h
  have he : (fun t : ℝ => quaternion (holonomy (fun i => expChart (t • A (linkAt p i))))) =
      (fun t : ℝ => quaternion (expChart (t • A (linkAt p 0)))*
        quaternion (expChart (t • A (linkAt p 1)))*star (quaternion (expChart (t • A (linkAt p 2))))*
          star (quaternion (expChart (t • A (linkAt p 3))))) := by
    funext t
    simp only [holonomy,quaternion_mul,SU2WilsonAveragedLinearization.quaternion_inv_star]
  rw [he]
  convert! h.deriv using 1
  simp [WilsonMaxwellBlock.curl,WilsonMaxwellBlock.curlAt,linkAt,map_add,sub_eq_add_neg]

lemma plaquette_hessian {n : ℕ} (A : Link 4 n → Vector) (p : Plaquette 4 n) :
    HasDerivAt (deriv (fun t : ℝ => SU2WilsonBlockIntegration.potential
      (holonomy (fun i => expChart (t • A (linkAt p i)))))) (‖WilsonMaxwellBlock.curl A p‖^2) 0 := by
  simpa only [deriv_holonomy,norm_imaginary] using potential_hessian
    (fun t : ℝ => holonomy (fun i => expChart (t • A (linkAt p i))))
    (contDiff_holonomy A p) (by simp [holonomy])

lemma hasDerivAt_deriv_sum {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (d : ι → ℝ)
    (hf : ∀ i, ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ (f i) t)
    (hd : ∀ i, HasDerivAt (deriv (f i)) (d i) 0) :
    HasDerivAt (deriv (fun t => ∑ i, f i t)) (∑ i, d i) 0 := by
  have h := HasDerivAt.fun_sum (u := (univ : Finset ι)) (fun i _ => hd i)
  apply h.congr_of_eventuallyEq
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, DifferentiableAt ℝ (f i) t := Filter.eventually_all.mpr hf
  filter_upwards [hnear] with t ht
  exact (HasDerivAt.fun_sum (fun i (_ : i ∈ (univ : Finset ι)) => (ht i).hasDerivAt)).deriv

/-- The Wilson convention has coefficient one half in its quadratic
Taylor term, hence coefficient one in this second derivative. -/
theorem wilson_action_hessian {n : ℕ} (A : Link 4 n → Vector) :
    HasDerivAt (deriv (fun t : ℝ => SU2WilsonAssembly.ScaleTwo.totalAction n
      (fun e => expChart (t • A e))))
      (∑ p : Plaquette 4 n, ‖WilsonMaxwellBlock.curl A p‖^2) 0 := by
  have he : (fun t : ℝ => SU2WilsonAssembly.ScaleTwo.totalAction n
      (fun e => expChart (t • A e))) =
      (fun t : ℝ => ∑ p : Plaquette 4 n, SU2WilsonBlockIntegration.potential
        (holonomy (fun i => expChart (t • A (linkAt p i))))) := by
    funext t
    rw [SU2WilsonAssembly.ScaleTwo.totalAction_apply]
  rw [he]
  exact hasDerivAt_deriv_sum _ _ (fun p => Filter.Eventually.of_forall (fun t =>
    ((contDiff_potential _ (contDiff_holonomy A p)).differentiable (by norm_num)).differentiableAt))
    (plaquette_hessian A)

lemma differentiableAt_negLogRho (s : ℝ) (v : ℝ → SU2) (f : ℝ → ℍ) (t : ℝ)
    (hv : DifferentiableAt ℝ (fun x => quaternion (v x)) t)
    (hf : DifferentiableAt ℝ f t) (hne : f t ≠ 0) :
    DifferentiableAt ℝ (fun x => -Real.log (rho s (f x) (v x))) t := by
  have he : (fun x => -Real.log (rho s (f x) (v x))) =
      (fun x => -s*⟪quaternion (v x),f x⟫_ℝ + Real.log (Z s (f x))) :=
    funext (fun x => negLogRho_eq s (v x) (f x))
  rw [he]
  exact ((hv.inner ℝ hf).const_mul (-s)).add (differentiableAt_logZ s f t hf hne)

lemma actual_kernel_differentiable_near {n : ℕ} (A : Link 4 (doubleIndex n) → Vector)
    (b : Vector) (l : Link 4 n) (s : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ (fun x : ℝ => -Real.log
      (rho s (mean (fun e => expChart (x • A e)) l) (expChart (x • b)))) t := by
  let P (ε : PathIndex) (t : ℝ) := quaternion (path (fun e => expChart (t • A e)) l ε)
  have hp (ε : PathIndex) : ContDiff ℝ 2 (P ε) :=
    contDiff_path (fun t e => expChart (t • A e)) (fun e => contDiff_expChart (A e)) l ε
  have hm : meanCurve P = (fun t : ℝ => mean (fun e => expChart (t • A e)) l) := rfl
  have hmc : ContDiff ℝ 2 (fun t : ℝ => mean (fun e => expChart (t • A e)) l) := by
    rw [←hm]
    exact contDiff_meanCurve P hp
  have hn : mean (fun e => expChart ((0:ℝ) • A e)) l ≠ 0 := by
    change meanCurve P 0 ≠ 0
    rw [meanCurve_zero P (fun ε => quaternion_path_zero A l ε)]
    exact one_ne_zero
  have hnear := hmc.continuous.continuousAt.eventually_ne hn
  filter_upwards [hnear] with t ht
  exact differentiableAt_negLogRho s _ _ t
    ((contDiff_expChart b).differentiable (by norm_num)).differentiableAt
    (hmc.differentiable (by norm_num)).differentiableAt ht

lemma relative_kernel_hessian {n : ℕ} (A : Link 4 (doubleIndex n) → Vector)
    (b : Vector) (l : Link 4 n) (s : ℝ) :
    HasDerivAt (deriv (fun t : ℝ => SU2WilsonAveragedClassical.relativeKernelCost s
      (mean (fun e => expChart (t • A e)) l) (expChart (t • b))))
      (s*‖b-SU2WilsonAveragedLinearization.colorBlock A l‖^2 +
        s*(1-radialMean s 1)*pathVariance A l) 0 := by
  simp only [SU2WilsonAveragedClassical.relativeKernelCost,deriv_add_const']
  exact actual_kernel_hessian A b l s

lemma relative_kernel_differentiable_near {n : ℕ} (A : Link 4 (doubleIndex n) → Vector)
    (b : Vector) (l : Link 4 n) (s : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ (fun x : ℝ => SU2WilsonAveragedClassical.relativeKernelCost s
      (mean (fun e => expChart (x • A e)) l) (expChart (x • b))) t :=
  (actual_kernel_differentiable_near A b l s).mono (fun _ h => h.add_const _)

lemma hasDerivAt_deriv_add {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ f t)
    (hg : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ g t)
    (hdf : HasDerivAt (deriv f) a 0) (hdg : HasDerivAt (deriv g) b 0) :
    HasDerivAt (deriv (fun t => f t+g t)) (a+b) 0 := by
  have h := hdf.add hdg
  apply h.congr_of_eventuallyEq
  filter_upwards [hf,hg] with t ht₁ ht₂
  exact deriv_fun_add ht₁ ht₂

/-- Exact second derivative of the full normalized joint cost at the
trivial background, for arbitrary fine and coarse Lie-algebra directions. -/
theorem actual_joint_hessian {n : ℕ} (A : Link 4 (doubleIndex n) → Vector)
    (B : Link 4 n → Vector) (α β : ℝ) :
    HasDerivAt (deriv (fun t : ℝ => SU2WilsonAveragedClassical.jointCost β α
      (fun l => expChart (t • B l)) (fun e => expChart (t • A e))))
      (β*(∑ p : Plaquette 4 (doubleIndex n), ‖WilsonMaxwellBlock.curl A p‖^2) +
        ∑ l : Link 4 n, ((α*β)*‖B l-SU2WilsonAveragedLinearization.colorBlock A l‖^2 +
          (α*β)*(1-radialMean (α*β) 1)*pathVariance A l)) 0 := by
  let action (t : ℝ) := SU2WilsonAssembly.ScaleTwo.totalAction (doubleIndex n)
    (fun e => expChart (t • A e))
  let kernels (l : Link 4 n) (t : ℝ) := SU2WilsonAveragedClassical.relativeKernelCost (α*β)
    (mean (fun e => expChart (t • A e)) l) (expChart (t • B l))
  have ha : Differentiable ℝ action := by
    have hc := ContDiff.sum (fun p (_ : p ∈ (univ : Finset (Plaquette 4 (doubleIndex n)))) =>
      contDiff_potential _ (contDiff_holonomy A p))
    have he : action = (fun t : ℝ => ∑ p : Plaquette 4 (doubleIndex n),
      SU2WilsonBlockIntegration.potential (holonomy (fun i => expChart (t • A (linkAt p i))))) :=
      funext (fun t => SU2WilsonAssembly.ScaleTwo.totalAction_apply _ _)
    rw [he]
    exact hc.differentiable (by norm_num)
  have hk (l : Link 4 n) : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ (kernels l) t :=
    relative_kernel_differentiable_near A (B l) l (α*β)
  have hkd := hasDerivAt_deriv_sum kernels _ hk
    (fun l => relative_kernel_hessian A (B l) l (α*β))
  have hkn : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ (fun x => ∑ l, kernels l x) t := by
    have hnear : ∀ᶠ t in 𝓝 (0:ℝ), ∀ l, DifferentiableAt ℝ (kernels l) t := Filter.eventually_all.mpr hk
    exact hnear.mono (fun t ht => (HasDerivAt.fun_sum
      (fun l (_ : l ∈ (univ : Finset (Link 4 n))) => (ht l).hasDerivAt)).differentiableAt)
  have had : HasDerivAt (deriv (fun t => β*action t))
      (β*∑ p : Plaquette 4 (doubleIndex n), ‖WilsonMaxwellBlock.curl A p‖^2) 0 := by
    have he : deriv (fun t => β*action t) = (fun t => β*deriv action t) :=
      funext (fun t => deriv_const_mul_field β)
    rw [he]
    exact (wilson_action_hessian A).const_mul β
  exact hasDerivAt_deriv_add (Filter.Eventually.of_forall (fun t => (ha t).const_mul β)) hkn had hkd

lemma curl_color_sum {n : ℕ} (A : Link 4 (doubleIndex n) → Vector) :
    (∑ p : Plaquette 4 (doubleIndex n), ‖WilsonMaxwellBlock.curl A p‖^2) =
      ∑ c : Fin 3, WilsonMaxwellBlock.curlEnergy (fun e => A e c) := by
  simp only [EuclideanSpace.real_norm_sq_eq,WilsonMaxwellBlock.curlEnergy]
  rw [sum_comm]
  rfl

lemma block_color_sum {n : ℕ} (A : Link 4 (doubleIndex n) → Vector) :
    (∑ l : Link 4 n, ‖SU2WilsonAveragedLinearization.colorBlock A l‖^2) =
      ∑ c : Fin 3, MaxwellAveragedGap.mass
        (fun l => SU2WilsonAveragedLinearization.colorBlock A l c) := by
  simp only [EuclideanSpace.real_norm_sq_eq,MaxwellAveragedGap.mass]
  rw [sum_comm]

/-- The actual Haar-density Hamiltonian has the certified quotient gap at
its trivial fine/coarse background, including the full kernel normalizer.
No claim about nontrivial backgrounds or chart remainders is made. -/
theorem actual_conditional_hessian_gap {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    {n : ℕ} (A : Link 4 (doubleIndex n) → Vector) :
    β*MaxwellAveragedGap.gapRate α *
      (∑ c : Fin 3, (Metric.infDist (WithLp.toLp 2 (fun e => A e c))
        (WilsonMaxwellBlock.gaugeSubspace n : Set (WilsonMaxwellBlock.LinkSpace n)))^2) ≤
      deriv (deriv (fun t : ℝ => SU2WilsonAveragedClassical.jointCost β α
        (1 : SU2WilsonAveragedBlock.Field n) (fun e => expChart (t • A e)))) 0 := by
  have h := (actual_joint_hessian A (0 : Link 4 n → Vector) α β).deriv
  simp only [Pi.zero_apply,smul_zero,expChart_zero,zero_sub,norm_neg] at h
  change _ ≤ deriv (deriv (fun t : ℝ => SU2WilsonAveragedClassical.jointCost β α
    (fun _ : Link 4 n => (1:SU2)) (fun e => expChart (t • A e)))) 0
  rw [h]
  have hgap := SU2WilsonAveragedLinearization.uniform_color_gap hα A
  have hscaled := mul_le_mul_of_nonneg_left hgap hβ
  have hrem : 0 ≤ ∑ l : Link 4 n,
      (α*β)*(1-radialMean (α*β) 1)*pathVariance A l :=
    sum_nonneg (fun l _ => mul_nonneg (mul_nonneg (mul_nonneg hα.le hβ)
      (sub_nonneg.mpr (radialMean_le_one (α*β) 1))) (pathVariance_nonneg A l))
  rw [←mul_sum] at hrem
  rw [sum_add_distrib,←mul_sum,←mul_sum,curl_color_sum,block_color_sum]
  nlinarith

/-! ## A uniform curvature bound for the normalizer correction -/

lemma normalizer_coefficient_le {s : ℝ} (hs : 0 ≤ s) : s*(1-radialMean s 1) ≤ 8 := by
  have h := integral_scaled_potential_le s hs
  have he (v : SU2) : Real.exp (-s*SU2WilsonBlockIntegration.potential v) =
      Real.exp (-s)*Real.exp (s*scalar v) := by
    rw [potential_eq,←Real.exp_add]
    congr 1
    ring
  have hnum (v : SU2) : SU2WilsonBlockIntegration.potential v*
      Real.exp (-s*SU2WilsonBlockIntegration.potential v) =
      Real.exp (-s)*(Real.exp (s*scalar v)-scalar v*Real.exp (s*scalar v)) := by
    rw [he,potential_eq]
    ring
  simp_rw [hnum,he] at h
  rw [integral_const_mul,integral_const_mul,integral_sub
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop))
    (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop))] at h
  have hpos := Real.exp_pos (-s)
  have hh : s*((∫ v : SU2, Real.exp (s*scalar v))-
      (∫ v : SU2, scalar v*Real.exp (s*scalar v))) ≤
      8*(∫ v : SU2, Real.exp (s*scalar v)) := by nlinarith
  have hZ := radialZ_pos s 1
  have hm : radialMoment s 1 = ∫ v : SU2, scalar v*Real.exp (s*scalar v) := by simp [radialMoment]
  have hz : radialZ s 1 = ∫ v : SU2, Real.exp (s*scalar v) := by simp [radialZ_eq]
  rw [←hz,←hm] at hh
  unfold radialMean
  apply (mul_le_mul_iff_left₀ hZ).mp
  have hcancel : s*(1-radialMoment s 1/radialZ s 1)*radialZ s 1 =
      s*(radialZ s 1-radialMoment s 1) := by field_simp
  rw [hcancel]
  exact hh

lemma real_variance_le_reference (p : PathIndex → ℝ) (a : ℝ) :
    (1/16:ℝ)*(∑ ε, (p ε)^2)-((1/16:ℝ)*∑ ε, p ε)^2 ≤
      (1/16:ℝ)*∑ ε, (p ε-a)^2 := by
  have h : (∑ ε, (p ε-a)^2) = (∑ ε, (p ε)^2)-2*a*(∑ ε, p ε)+16*a^2 := by
    simp_rw [show ∀ ε, (p ε-a)^2=(p ε)^2-(2*a)*(p ε)+a^2 by intro ε;ring]
    rw [sum_add_distrib,sum_sub_distrib]
    simp only [←mul_sum,sum_const,card_univ,nsmul_eq_mul]
    norm_num [PathIndex,MaxwellAveragedBlock.Cell,Fintype.card_fun,Fintype.card_fin]
  rw [h]
  nlinarith [sq_nonneg ((1/16:ℝ)*(∑ ε, p ε)-a)]

lemma pathSum_sub_reference {n : ℕ} (A : Link 4 (doubleIndex n) → ℝ)
    (l : Link 4 n) (ε : PathIndex) :
    SU2WilsonAveragedLinearization.pathSum A l ε-WilsonMaxwellBlock.linearBlock A l =
      MaxwellAveragedGap.fluctuation A (MaxwellAveragedBlock.cellPoint l.1 ε,l.2)+
      MaxwellAveragedGap.fluctuation A (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2) := by
  rw [SU2WilsonAveragedLinearization.pathSum_eq_rooted_pair]
  have h := MaxwellAveragedBlock.lift_cell_pair (WilsonMaxwellBlock.linearBlock A) l.1 ε l.2
  simp only [MaxwellAveragedGap.fluctuation,Pi.sub_apply]
  linarith

lemma sum_cells_mass {n : ℕ} (T : Link 4 (doubleIndex n) → ℝ) :
    (∑ l : Link 4 n, ∑ ε : PathIndex, (T (MaxwellAveragedBlock.cellPoint l.1 ε,l.2))^2) =
      MaxwellAveragedGap.mass T := by
  simp only [Fintype.sum_prod_type,MaxwellAveragedGap.mass]
  rw [sum_comm,sum_comm (s := univ) (t := (univ : Finset (Fin 4)))]
  apply sum_congr rfl
  intro μ _
  exact MaxwellAveragedBlock.sum_cells (fun z => (T (z,μ))^2)

lemma sum_cells_shift_mass {n : ℕ} (T : Link 4 (doubleIndex n) → ℝ) :
    (∑ l : Link 4 n, ∑ ε : PathIndex, (T (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2))^2) =
      MaxwellAveragedGap.mass T := by
  simp only [Fintype.sum_prod_type,MaxwellAveragedGap.mass]
  rw [sum_comm,sum_comm (s := univ) (t := (univ : Finset (Fin 4)))]
  apply sum_congr rfl
  intro μ _
  exact MaxwellAveragedBlock.sum_cells_shift (fun z => (T (z,μ))^2) (step μ)

lemma sum_scalar_variance_le {n : ℕ} (A : Link 4 (doubleIndex n) → ℝ) :
    (∑ l : Link 4 n, ((1/16:ℝ)*(∑ ε : PathIndex, (SU2WilsonAveragedLinearization.pathSum A l ε)^2)-
      (MaxwellAveragedGap.block A l)^2)) ≤ 1024*WilsonMaxwellBlock.curlEnergy A := by
  let T := MaxwellAveragedGap.fluctuation A
  have hp (l : Link 4 n) (ε : PathIndex) :
      (SU2WilsonAveragedLinearization.pathSum A l ε-WilsonMaxwellBlock.linearBlock A l)^2 ≤
        2*((T (MaxwellAveragedBlock.cellPoint l.1 ε,l.2))^2+
          (T (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2))^2) := by
    rw [pathSum_sub_reference]
    change (T _+T _)^2 ≤ _
    nlinarith [sq_nonneg (T (MaxwellAveragedBlock.cellPoint l.1 ε,l.2)-
      T (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2))]
  have hr (l : Link 4 n) := real_variance_le_reference
    (fun ε => SU2WilsonAveragedLinearization.pathSum A l ε) (WilsonMaxwellBlock.linearBlock A l)
  simp_rw [←SU2WilsonAveragedLinearization.block_eq_average_pathSum] at hr
  calc
    _ ≤ ∑ l : Link 4 n, (1/16:ℝ)*∑ ε : PathIndex,
        (SU2WilsonAveragedLinearization.pathSum A l ε-WilsonMaxwellBlock.linearBlock A l)^2 :=
      sum_le_sum (fun l _ => hr l)
    _ ≤ ∑ l : Link 4 n, (1/16:ℝ)*∑ ε : PathIndex,
        2*((T (MaxwellAveragedBlock.cellPoint l.1 ε,l.2))^2+
          (T (MaxwellAveragedBlock.cellPoint l.1 ε+step l.2,l.2))^2) := by
      gcongr with l _ ε _
      exact hp l ε
    _ = (1/4:ℝ)*MaxwellAveragedGap.mass T := by
      simp only [←mul_sum,sum_add_distrib]
      rw [sum_cells_mass,sum_cells_shift_mass]
      ring
    _ ≤ _ := by linarith [MaxwellAveragedGap.mass_fluctuation_le A]

/-- Path variance has a volume-independent curvature budget. -/
theorem sum_pathVariance_le {n : ℕ} (A : Link 4 (doubleIndex n) → Vector) :
    (∑ l : Link 4 n, pathVariance A l) ≤
      1024*(∑ p : Plaquette 4 (doubleIndex n), ‖WilsonMaxwellBlock.curl A p‖^2) := by
  have he (l : Link 4 n) : pathVariance A l =
      ∑ c : Fin 3, ((1/16:ℝ)*∑ ε : PathIndex,
        (SU2WilsonAveragedLinearization.pathSum (fun e => A e c) l ε)^2-
          (MaxwellAveragedGap.block (fun e => A e c) l)^2) := by
    simp only [pathVariance,EuclideanSpace.real_norm_sq_eq,
      SU2WilsonAveragedLinearization.colorBlock_apply]
    rw [sum_sub_distrib,←mul_sum,
      sum_comm (s := (univ : Finset PathIndex)) (t := (univ : Finset (Fin 3)))]
    rfl
  simp_rw [he]
  rw [sum_comm,curl_color_sum,mul_sum]
  exact sum_le_sum (fun c _ => sum_scalar_variance_le (fun e => A e c))

/-- The classical quadratic part of the joint Taylor expansion is beta/2
times this form. The finite-s normalizer supplies its separate correction. -/
def quadraticAction {n : ℕ} (α : ℝ) (A : Link 4 (doubleIndex n) → Vector)
    (B : Link 4 n → Vector) : ℝ :=
  (∑ p : Plaquette 4 (doubleIndex n), ‖WilsonMaxwellBlock.curl A p‖^2) +
    α*∑ l : Link 4 n, ‖B l-SU2WilsonAveragedLinearization.colorBlock A l‖^2

/-- The full finite-temperature Hessian differs from its classical tangent
form by a nonnegative, volume-independent curvature error. -/
theorem actual_joint_hessian_error {n : ℕ} (A : Link 4 (doubleIndex n) → Vector)
    (B : Link 4 n → Vector) {α β : ℝ} (hs : 0 ≤ α*β) :
    0 ≤ deriv (deriv (fun t : ℝ => SU2WilsonAveragedClassical.jointCost β α
        (fun l => expChart (t • B l)) (fun e => expChart (t • A e)))) 0 -
      β*quadraticAction α A B ∧
    deriv (deriv (fun t : ℝ => SU2WilsonAveragedClassical.jointCost β α
        (fun l => expChart (t • B l)) (fun e => expChart (t • A e)))) 0 -
      β*quadraticAction α A B ≤
        8192*(∑ p : Plaquette 4 (doubleIndex n), ‖WilsonMaxwellBlock.curl A p‖^2) := by
  rw [(actual_joint_hessian A B α β).deriv]
  have he : β*(∑ p : Plaquette 4 (doubleIndex n), ‖WilsonMaxwellBlock.curl A p‖^2) +
      (∑ l : Link 4 n, ((α*β)*‖B l-SU2WilsonAveragedLinearization.colorBlock A l‖^2 +
        (α*β)*(1-radialMean (α*β) 1)*pathVariance A l)) - β*quadraticAction α A B =
      ((α*β)*(1-radialMean (α*β) 1))*(∑ l : Link 4 n, pathVariance A l) := by
    unfold quadraticAction
    rw [sum_add_distrib,←mul_sum,←mul_sum]
    ring
  rw [he]
  have hcoef := mul_nonneg hs (sub_nonneg.mpr (radialMean_le_one (α*β) 1))
  have hvar := sum_nonneg (fun l (_ : l ∈ (univ : Finset (Link 4 n))) => pathVariance_nonneg A l)
  refine ⟨mul_nonneg hcoef hvar,?_⟩
  have hmul := mul_le_mul_of_nonneg_right (normalizer_coefficient_le hs) hvar
  have hmax := sum_pathVariance_le A
  nlinarith

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedHessian
