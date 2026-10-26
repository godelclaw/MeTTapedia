import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedNormalizerHessian
import Mettapedia.QuantumTheory.YangMills.WilsonBoundaryResponse

/-!
# Bounded-score cumulants controlled by the actual variance

For a bounded mark under a positive compact weighted law, its third and
fourth self-cumulants are bounded by `2 B Var` and `7 B² Var`. The variance
is computed under the same density; no Gaussian comparison is used.

The actual normalized SU(2) scalar Haar tilt therefore has scaled third
and fourth cumulants bounded by `208` and `728`. These are radial kernel
responses. Ordered path contacts, spatial estimates and nonlinear
generated-law stability require their own bounds.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory

namespace Mettapedia.QuantumTheory.YangMills.WilsonCumulantVariance
open WilsonBlockElimination

lemma thirdMoment_eq_centeredProducts {A : Type*} [CommRing A] [Algebra ℝ A]
    (P : A →ₗ[ℝ] ℝ) (hP : P 1=1) (F G H : A) :
    thirdMoment P F G H = P ((F-(P F) • 1)*(G-(P G) • 1)*(H-(P H) • 1)) := by
  simp only [thirdMoment, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    one_mul, mul_one, map_sub, map_smul, hP, smul_eq_mul]
  ring

section Weighted
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

lemma thirdCumulant_eq_centeredProducts (W F G H : C(X,ℝ)) (hW : ∀ x,0<W x) :
    thirdCumulant μ W F G H =
      expectation μ W (centered μ W F*centered μ W G*centered μ W H) :=
  thirdMoment_eq_centeredProducts (expectationLinear μ W) (expectation_one μ W hW) F G H

lemma expectation_centered_square (W F : C(X,ℝ)) (hW : ∀ x,0<W x) :
    expectation μ W (centered μ W F*centered μ W F)=covariance μ W F F := by
  have h := covariance_centered μ W F F hW
  simpa only [covariance, expectation_centered μ W F hW, mul_zero, sub_zero] using h

theorem abs_thirdCumulant_self_le (W F : C(X,ℝ)) (hW : ∀ x,0<W x)
    {B : ℝ} (_hB : 0≤B) (hF : ∀ x,|F x|≤B) :
    |thirdCumulant μ W F F F| ≤ 2*B*covariance μ W F F := by
  let f := centered μ W F
  have hf (x : X) : |f x|≤2*B := abs_centered_le μ W F hW hF x
  have hu := expectation_mono μ W (f*f*f) (ContinuousMap.const X (2*B) * (f*f)) hW (fun x => by
    have h := (abs_le.mp (hf x)).2
    change f x*f x*f x≤(2*B)*(f x*f x)
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (f x))])
  have hl := expectation_mono μ W (ContinuousMap.const X (-2*B) * (f*f)) (f*f*f) hW (fun x => by
    have h := (abs_le.mp (hf x)).1
    change (-2*B)*(f x*f x)≤f x*f x*f x
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (f x))])
  rw [expectation_const_mul] at hu hl
  have he : expectation μ W (f*f)=covariance μ W F F := expectation_centered_square μ W F hW
  rw [he] at hu hl
  rw [thirdCumulant_eq_centeredProducts μ W F F F hW]
  exact abs_le.mpr ⟨by dsimp [f] at hl; nlinarith only [hl], hu⟩

theorem abs_fourthCumulant_self_le (W F : C(X,ℝ)) (hW : ∀ x,0<W x)
    {B : ℝ} (hB : 0≤B) (hF : ∀ x,|F x|≤B) :
    |fourthCumulant μ W F F F F| ≤ 7*B^2*covariance μ W F F := by
  let f := centered μ W F
  have hf (x : X) : |f x|≤2*B := abs_centered_le μ W F hW hF x
  have hp := expectation_nonneg μ W (f*f*f*f) hW (fun x => by
    change 0≤f x*f x*f x*f x
    nlinarith [sq_nonneg (f x*f x)])
  have hu := expectation_mono μ W (f*f*f*f) (ContinuousMap.const X (4*B^2) * (f*f)) hW (fun x => by
    have h := sq_le_sq₀ (abs_nonneg (f x)) (mul_nonneg (by norm_num) hB) |>.mpr (hf x)
    rw [sq_abs] at h
    change f x*f x*f x*f x≤(4*B^2)*(f x*f x)
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (f x))])
  rw [expectation_const_mul, show expectation μ W (f*f)=covariance μ W F F from
    expectation_centered_square μ W F hW] at hu
  have hv := covariance_self_le_sq μ W F hW hB hF
  have hv0 := covariance_self_nonneg μ W F hW
  have hv2 : (covariance μ W F F)^2≤B^2*covariance μ W F F := by
    nlinarith [mul_le_mul_of_nonneg_right hv hv0]
  rw [fourthCumulant_eq_centeredProducts μ W F F F F hW]
  change |expectation μ W (f*f*f*f)-covariance μ W F F*covariance μ W F F-
      covariance μ W F F*covariance μ W F F-covariance μ W F F*covariance μ W F F|≤_
  apply abs_le.mpr
  constructor <;> nlinarith only [hp,hu,hv2]

end Weighted

namespace SU2Radial
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open SU2WilsonBlockIntegration SU2WilsonBlockIntegration.Thermal
open SU2WilsonAveragedHessian SU2WilsonAveragedNormalizerHessian

def scalarMark : C(SU2,ℝ) := ⟨scalar,continuous_scalar⟩

lemma weight_apply (s : ℝ) (v : SU2) : weight s 1 v=Real.exp (s*scalar v) := by
  simp only [weight, ContinuousMap.coe_mk, pairing, Quaternion.inner_def, star_one,
    mul_one, scalar_eq_quaternion_re]

lemma expectation_scalar (s : ℝ) : expectation volume (weight s 1) scalarMark=radialMean s 1 := by
  unfold expectation radialMean radialMoment
  simp only [weight_apply, scalarMark, ContinuousMap.coe_mk, radialZ_eq, mul_one]
  simp only [mul_comm]

lemma covariance_scalar (s : ℝ) : covariance volume (weight s 1) scalarMark scalarMark=radialVariance s := by
  unfold covariance radialVariance
  rw [expectation_scalar]
  unfold expectation radialSecondMoment
  simp only [weight_apply, scalarMark, ContinuousMap.mul_apply, ContinuousMap.coe_mk,
    radialZ_eq, mul_one, pow_two]
  congr 1
  congr 1
  apply integral_congr_ae
  filter_upwards [] with v
  ring

/-- Actual tilted Haar third cumulant, uniformly in its nonnegative parameter. -/
theorem scaled_thirdCumulant_le {s : ℝ} (hs : 0≤s) :
    s^2*|thirdCumulant volume (weight s 1) scalarMark scalarMark scalarMark|≤208 := by
  have h := abs_thirdCumulant_self_le volume (weight s 1) scalarMark (weight_pos s 1)
    (by norm_num : (0:ℝ)≤1) (fun v => by
      exact abs_le.mpr (scalar_bounds v))
  rw [covariance_scalar] at h
  have hmul := mul_le_mul_of_nonneg_left h (sq_nonneg s)
  nlinarith [scaled_radialVariance_le hs]

/-- Actual tilted Haar fourth cumulant; no Gaussian or Bessel approximation. -/
theorem scaled_fourthCumulant_le {s : ℝ} (hs : 0≤s) :
    s^2*|fourthCumulant volume (weight s 1) scalarMark scalarMark scalarMark scalarMark|≤728 := by
  have h := abs_fourthCumulant_self_le volume (weight s 1) scalarMark (weight_pos s 1)
    (by norm_num : (0:ℝ)≤1) (fun v => by
      exact abs_le.mpr (scalar_bounds v))
  rw [covariance_scalar] at h
  have hmul := mul_le_mul_of_nonneg_left h (sq_nonneg s)
  nlinarith [scaled_radialVariance_le hs]

private lemma continuous_weight_parameter :
    Continuous (fun p : ℝ × SU2 => weight p.1 1 p.2) := by
  simp only [weight_apply]
  fun_prop

private lemma hasDerivAt_weight_parameter (s : ℝ) (v : SU2) :
    HasDerivAt (fun t => weight t 1 v) (-(-1:ℝ)*(weight s 1 v*scalarMark v)) s := by
  simp only [weight_apply, scalarMark, ContinuousMap.coe_mk]
  convert! (((hasDerivAt_id s).mul_const (scalar v)).exp) using 1
  simp [mul_comm]

/-- Differentiation is under the same actual Haar tilt. The mark is fixed,
so the covariance derivative is its genuine third cumulant. -/
lemma hasDerivAt_radialVariance (s : ℝ) :
    HasDerivAt radialVariance
      (thirdCumulant volume (weight s 1) scalarMark scalarMark scalarMark) s := by
  have hc : Continuous (fun p : ℝ × SU2 => scalarMark p.2) :=
    scalarMark.continuous.comp continuous_snd
  have hz : Continuous (fun p : ℝ × SU2 => (0 : C(SU2,ℝ)) p.2) := continuous_const
  have h := WilsonBoundaryResponse.hasDerivAt_covariance volume (-1)
    (fun t => weight t 1) (fun _ => scalarMark) (fun _ => scalarMark) (fun _ => scalarMark)
    (fun _ => 0) (fun _ => 0) continuous_weight_parameter hc hc hc hz hz
    hasDerivAt_weight_parameter (fun t v => hasDerivAt_const t (scalarMark v))
    (fun t v => hasDerivAt_const t (scalarMark v)) s (weight_pos s 1)
  have he : (fun t => covariance volume (weight t 1) scalarMark scalarMark)=radialVariance :=
    funext covariance_scalar
  rw [he] at h
  simpa only [covariance, zero_mul, mul_zero, expectation_zero, sub_zero,
    zero_add, add_zero, neg_one_mul, sub_neg_eq_add] using h

/-- The next derivative is the fourth cumulant, with all three variance
pairings retained in the existing cumulant definition. -/
lemma hasDerivAt_thirdCumulant (s : ℝ) :
    HasDerivAt (fun t => thirdCumulant volume (weight t 1) scalarMark scalarMark scalarMark)
      (fourthCumulant volume (weight s 1) scalarMark scalarMark scalarMark scalarMark) s := by
  have hc : Continuous (fun p : ℝ × SU2 => scalarMark p.2) :=
    scalarMark.continuous.comp continuous_snd
  have hz : Continuous (fun p : ℝ × SU2 => (0 : C(SU2,ℝ)) p.2) := continuous_const
  have h := WilsonBoundaryResponse.hasDerivAt_thirdCumulant volume (-1)
    (fun t => weight t 1) (fun _ => scalarMark) (fun _ => scalarMark) (fun _ => scalarMark)
    (fun _ => scalarMark) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    continuous_weight_parameter hc hc hc hc hz hz hz hasDerivAt_weight_parameter
    (fun t v => hasDerivAt_const t (scalarMark v))
    (fun t v => hasDerivAt_const t (scalarMark v))
    (fun t v => hasDerivAt_const t (scalarMark v)) s (weight_pos s 1)
  have h0 : thirdCumulant volume (weight s 1) 0 scalarMark scalarMark=0 := by
    simp [thirdCumulant, thirdMoment]
  have h1 : thirdCumulant volume (weight s 1) scalarMark 0 scalarMark=0 := by
    simp [thirdCumulant, thirdMoment]
  have h2 : thirdCumulant volume (weight s 1) scalarMark scalarMark 0=0 := by
    simp [thirdCumulant, thirdMoment]
  simpa only [h0,h1,h2,zero_add,add_zero,neg_one_mul,sub_neg_eq_add] using h

lemma hasDerivAt_radialRemainder_second (s r : ℝ) :
    HasDerivAt (deriv (deriv (SU2WilsonAveragedNormalizer.radialRemainder s)))
      (s^3*thirdCumulant volume (weight (s*r) 1) scalarMark scalarMark scalarMark) r := by
  have he : deriv (deriv (SU2WilsonAveragedNormalizer.radialRemainder s))=
      (fun t => s^2*radialVariance (s*t)) :=
    funext (fun t => (hasDerivAt_deriv_radialRemainder s t).deriv)
  rw [he]
  convert! ((hasDerivAt_radialVariance (s*r)).comp r
    ((hasDerivAt_id r).const_mul s)).const_mul (s^2) using 1
  ring

lemma hasDerivAt_radialRemainder_third (s r : ℝ) :
    HasDerivAt (deriv (deriv (deriv (SU2WilsonAveragedNormalizer.radialRemainder s))))
      (s^4*fourthCumulant volume (weight (s*r) 1) scalarMark scalarMark scalarMark scalarMark) r := by
  have he : deriv (deriv (deriv (SU2WilsonAveragedNormalizer.radialRemainder s)))=
      (fun t => s^3*thirdCumulant volume (weight (s*t) 1) scalarMark scalarMark scalarMark) :=
    funext (fun t => (hasDerivAt_radialRemainder_second s t).deriv)
  rw [he]
  convert! ((hasDerivAt_thirdCumulant (s*r)).comp r
    ((hasDerivAt_id r).const_mul s)).const_mul (s^3) using 1
  ring

/-- Genuine third radial derivative away from the zero centre. The bound
is for the normalized Haar integral, not a Gaussian approximation. -/
theorem abs_thirdDeriv_radialRemainder_le {s r : ℝ} (hs : 0≤s) (hr : 0<r) :
    |deriv (deriv (deriv (SU2WilsonAveragedNormalizer.radialRemainder s))) r|≤
      208*s/r^2 := by
  rw [(hasDerivAt_radialRemainder_second s r).deriv, abs_mul,
    abs_of_nonneg (pow_nonneg hs 3)]
  have h := scaled_thirdCumulant_le (mul_nonneg hs hr.le)
  apply (le_div_iff₀ (sq_pos_of_pos hr)).2
  calc
    s^3*|thirdCumulant volume (weight (s*r) 1) scalarMark scalarMark scalarMark| * r^2 =
        s*((s*r)^2*|thirdCumulant volume (weight (s*r) 1) scalarMark scalarMark scalarMark|) := by ring
    _ ≤ s*208 := mul_le_mul_of_nonneg_left h hs
    _ = 208*s := by ring

/-- Genuine fourth radial derivative with all three covariance pairings. -/
theorem abs_fourthDeriv_radialRemainder_le {s r : ℝ} (hs : 0≤s) (hr : 0<r) :
    |deriv (deriv (deriv (deriv (SU2WilsonAveragedNormalizer.radialRemainder s)))) r|≤
      728*s^2/r^2 := by
  rw [(hasDerivAt_radialRemainder_third s r).deriv, abs_mul,
    abs_of_nonneg (pow_nonneg hs 4)]
  have h := scaled_fourthCumulant_le (mul_nonneg hs hr.le)
  apply (le_div_iff₀ (sq_pos_of_pos hr)).2
  calc
    s^4*|fourthCumulant volume (weight (s*r) 1) scalarMark scalarMark scalarMark scalarMark| * r^2 =
        s^2*((s*r)^2*|fourthCumulant volume (weight (s*r) 1) scalarMark scalarMark scalarMark scalarMark|) := by ring
    _ ≤ s^2*728 := mul_le_mul_of_nonneg_left h (sq_nonneg s)
    _ = 728*s^2 := by ring

theorem abs_thirdDeriv_radialRemainder_le_half {s r : ℝ} (hs : 0≤s) (hr : 1/2≤r) :
    |deriv (deriv (deriv (SU2WilsonAveragedNormalizer.radialRemainder s))) r|≤832*s := by
  have hr0 : 0<r := by linarith
  apply (abs_thirdDeriv_radialRemainder_le hs hr0).trans
  apply (div_le_iff₀ (sq_pos_of_pos hr0)).2
  nlinarith [mul_nonneg hs (show 0≤r^2-1/4 by nlinarith)]

theorem abs_fourthDeriv_radialRemainder_le_half {s r : ℝ} (hs : 0≤s) (hr : 1/2≤r) :
    |deriv (deriv (deriv (deriv (SU2WilsonAveragedNormalizer.radialRemainder s)))) r|≤2912*s^2 := by
  have hr0 : 0<r := by linarith
  apply (abs_fourthDeriv_radialRemainder_le hs hr0).trans
  apply (div_le_iff₀ (sq_pos_of_pos hr0)).2
  nlinarith [mul_nonneg (sq_nonneg s) (show 0≤r^2-1/4 by nlinarith)]

end SU2Radial
end Mettapedia.QuantumTheory.YangMills.WilsonCumulantVariance
