import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedNormalizerHessian
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedFiniteEnergy
import Mettapedia.QuantumTheory.YangMills.WilsonBoundaryResponse

/-!
# Bounded-score cumulants controlled by the actual variance

For a bounded mark under a positive compact weighted law, its third and
fourth self-cumulants are bounded by `2 B Var` and `7 B² Var`. The variance
is computed under the same density; no Gaussian comparison is used.

The actual normalized SU(2) scalar Haar tilt has variance-scaled third
and fourth cumulants bounded by `208` and `728`. Its exact thermal mismatch
moments also give full cubic and quartic scaling. Consequently the true
third and fourth radial normalizer derivatives are bounded independently
of the tilt parameter on every fixed positive-radius interval.

These are radial kernel responses under the same normalized Haar law.
Ordered path contacts, spatial estimates and nonlinear generated-law
stability require their own bounds.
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

/-- Translation drops out of a third self-cumulant; scaling retains its
third power. The normalization hypothesis is essential. -/
lemma thirdMoment_affine_self {A : Type*} [CommRing A] [Algebra ℝ A]
    (P : A →ₗ[ℝ] ℝ) (hP : P 1=1) (F : A) (a b : ℝ) :
    thirdMoment P (a • F+b • 1) (a • F+b • 1) (a • F+b • 1)=
      a^3*thirdMoment P F F F := by
  simp only [thirdMoment, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, map_add, map_smul, hP, smul_eq_mul]
  ring

/-- Fourth self-cumulants have fourth-degree affine transport. -/
lemma fourthMoment_affine_self {A : Type*} [CommRing A] [Algebra ℝ A]
    (P : A →ₗ[ℝ] ℝ) (hP : P 1=1) (F : A) (a b : ℝ) :
    fourthMoment P (a • F+b • 1) (a • F+b • 1) (a • F+b • 1) (a • F+b • 1)=
      a^4*fourthMoment P F F F F := by
  simp only [fourthMoment, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, map_add, map_smul, hP, smul_eq_mul, nsmul_eq_mul]
  ring

/-- Nonnegative raw moments give an explicit bound without replacing the
law in the cumulant by a reference law. -/
lemma abs_thirdMoment_self_le_of_moments {A : Type*} [CommRing A]
    (P : A → ℝ) (F : A) {M₁ M₂ M₃ : ℝ}
    (h₁ : 0≤P F) (h₂ : 0≤P (F^2)) (h₃ : 0≤P (F^3))
    (hM₁ : P F≤M₁) (hM₂ : P (F^2)≤M₂) (hM₃ : P (F^3)≤M₃) :
    |thirdMoment P F F F|≤M₃+3*M₁*M₂+2*M₁^3 := by
  have hM₁0 := h₁.trans hM₁
  have hm12 : P F*P (F^2)≤M₁*M₂ := mul_le_mul hM₁ hM₂ h₂ hM₁0
  have hm3 : (P F)^3≤M₁^3 := pow_le_pow_left₀ h₁ hM₁ 3
  have he : thirdMoment P F F F=P (F^3)-3*(P F*P (F^2))+2*(P F)^3 := by
    simp only [thirdMoment, smul_eq_mul, pow_succ, pow_zero, one_mul]
    ring
  rw [he]
  apply abs_le.mpr
  constructor
  · nlinarith only [h₃, hm12, pow_nonneg h₁ 3, hM₃, h₂,
      mul_nonneg hM₁0 (h₂.trans hM₂), pow_nonneg hM₁0 3]
  · nlinarith only [hM₃, hm3, hm12, mul_nonneg h₁ h₂,
      mul_nonneg hM₁0 (h₂.trans hM₂)]

lemma abs_fourthMoment_self_le_of_moments {A : Type*} [CommRing A]
    (P : A → ℝ) (F : A) {M₁ M₂ M₃ M₄ : ℝ}
    (h₁ : 0≤P F) (h₂ : 0≤P (F^2)) (h₃ : 0≤P (F^3)) (h₄ : 0≤P (F^4))
    (hM₁ : P F≤M₁) (hM₂ : P (F^2)≤M₂) (hM₃ : P (F^3)≤M₃)
    (hM₄ : P (F^4)≤M₄) :
    |fourthMoment P F F F F|≤
      M₄+4*M₁*M₃+3*M₂^2+12*M₁^2*M₂+6*M₁^4 := by
  have hM₁0 := h₁.trans hM₁
  have hM₂0 := h₂.trans hM₂
  have hm13 : P F*P (F^3)≤M₁*M₃ := mul_le_mul hM₁ hM₃ h₃ hM₁0
  have hm22 : (P (F^2))^2≤M₂^2 := pow_le_pow_left₀ h₂ hM₂ 2
  have hm112 : (P F)^2*P (F^2)≤M₁^2*M₂ :=
    mul_le_mul (pow_le_pow_left₀ h₁ hM₁ 2) hM₂ h₂ (sq_nonneg M₁)
  have hm14 : (P F)^4≤M₁^4 := pow_le_pow_left₀ h₁ hM₁ 4
  have he : fourthMoment P F F F F=
      P (F^4)-4*(P F*P (F^3))-3*(P (F^2))^2+
        12*(P F)^2*P (F^2)-6*(P F)^4 := by
    simp only [fourthMoment, nsmul_eq_mul, pow_succ, pow_zero, one_mul]
    ring
  rw [he]
  apply abs_le.mpr
  constructor
  · nlinarith only [h₄, hm13, hm22, hm14,
      mul_nonneg (sq_nonneg (P F)) h₂, h₄.trans hM₄,
      mul_nonneg (sq_nonneg M₁) hM₂0]
  · nlinarith only [hM₄, hm112, mul_nonneg h₁ h₃,
      sq_nonneg (P (F^2)), pow_nonneg h₁ 4,
      mul_nonneg hM₁0 (h₃.trans hM₃), sq_nonneg M₂, pow_nonneg hM₁0 4]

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

/-- The nonnegative thermally scaled mismatch under the actual scalar
Haar tilt. Affine transport will remove its constant part in cumulants. -/
def thermalMismatchMark (s : ℝ) : C(SU2,ℝ) := (-s) • scalarMark+s • 1

lemma thermalMismatchMark_apply (s : ℝ) (v : SU2) :
    thermalMismatchMark s v=s*(1-scalar v) := by
  simp only [thermalMismatchMark, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.one_apply, scalarMark, ContinuousMap.coe_mk, smul_eq_mul]
  ring

lemma thermalMismatchMark_nonneg {s : ℝ} (hs : 0≤s) (v : SU2) :
    0≤thermalMismatchMark s v := by
  rw [thermalMismatchMark_apply]
  exact mul_nonneg hs (sub_nonneg.mpr (scalar_bounds v).2)

/-- All moments are taken under the original normalized Haar tilt. -/
theorem thermalMismatchMark_moment_le {s : ℝ} (hs : 0≤s) (k : ℕ) :
    expectation volume (weight s 1) (thermalMismatchMark s^k)≤
      (k.factorial:ℝ)*Real.exp 8/(1/2:ℝ)^k := by
  have he (F : C(SU2,ℝ)) : expectation volume (weight s 1) F=
      ∫v : SU2,F v*rho s 1 v := by
    unfold expectation
    simp only [rho,←mul_div_assoc,integral_div]
    congr 1
    exact integral_congr_ae (ae_of_all _ (fun _=>mul_comm _ _))
  rw [he]
  convert SU2WilsonAveragedFiniteEnergy.kernel_mismatch_moment_le hs (1:Quaternion ℝ) k using 1
  congr 1
  funext v
  simp only [ContinuousMap.pow_apply, thermalMismatchMark_apply, norm_one,
    pairing, Quaternion.inner_def, star_one, mul_one, scalar_eq_quaternion_re]

lemma thermalMismatchMark_moment_nonneg {s : ℝ} (hs : 0≤s) (k : ℕ) :
    0≤expectation volume (weight s 1) (thermalMismatchMark s^k) :=
  expectation_nonneg volume (weight s 1) _ (weight_pos s 1)
    (fun v=>pow_nonneg (thermalMismatchMark_nonneg hs v) k)

/-- A finite constant independent of the Haar-tilt parameter. -/
def thermalThirdConstant : ℝ :=
  48*Real.exp 8+48*(Real.exp 8)^2+16*(Real.exp 8)^3

def thermalFourthConstant : ℝ :=
  384*Real.exp 8+576*(Real.exp 8)^2+384*(Real.exp 8)^3+96*(Real.exp 8)^4

/-- The third cumulant has the full cubic thermal scaling, uniformly in
every nonnegative tilt. No limiting or Gaussian law is substituted. -/
theorem thermal_scaled_thirdCumulant_le {s : ℝ} (hs : 0≤s) :
    s^3*|thirdCumulant volume (weight s 1) scalarMark scalarMark scalarMark|≤
      thermalThirdConstant := by
  have h₁ := thermalMismatchMark_moment_le hs 1
  have h₂ := thermalMismatchMark_moment_le hs 2
  have h₃ := thermalMismatchMark_moment_le hs 3
  norm_num at h₁ h₂ h₃
  have h := abs_thirdMoment_self_le_of_moments
    (expectation volume (weight s 1)) (thermalMismatchMark s)
    (by simpa only [pow_one] using thermalMismatchMark_moment_nonneg hs 1)
    (thermalMismatchMark_moment_nonneg hs 2)
    (thermalMismatchMark_moment_nonneg hs 3) h₁ h₂ h₃
  have ha := thirdMoment_affine_self (expectationLinear volume (weight s 1))
    (expectation_one volume (weight s 1) (weight_pos s 1)) scalarMark (-s) s
  change thirdMoment (expectation volume (weight s 1)) (thermalMismatchMark s)
    (thermalMismatchMark s) (thermalMismatchMark s)=
      (-s)^3*thirdCumulant volume (weight s 1) scalarMark scalarMark scalarMark at ha
  rw [ha,abs_mul,abs_pow,abs_neg,abs_of_nonneg hs] at h
  apply h.trans
  dsimp [thermalThirdConstant]
  ring_nf
  exact le_rfl

/-- The fourth thermal scaling retains every pairing term in the true
fourth cumulant of the same normalized Haar law. -/
theorem thermal_scaled_fourthCumulant_le {s : ℝ} (hs : 0≤s) :
    s^4*|fourthCumulant volume (weight s 1) scalarMark scalarMark scalarMark scalarMark|≤
      thermalFourthConstant := by
  have h₁ := thermalMismatchMark_moment_le hs 1
  have h₂ := thermalMismatchMark_moment_le hs 2
  have h₃ := thermalMismatchMark_moment_le hs 3
  have h₄ := thermalMismatchMark_moment_le hs 4
  norm_num at h₁ h₂ h₃ h₄
  have h := abs_fourthMoment_self_le_of_moments
    (expectation volume (weight s 1)) (thermalMismatchMark s)
    (by simpa only [pow_one] using thermalMismatchMark_moment_nonneg hs 1)
    (thermalMismatchMark_moment_nonneg hs 2)
    (thermalMismatchMark_moment_nonneg hs 3)
    (thermalMismatchMark_moment_nonneg hs 4) h₁ h₂ h₃ h₄
  have ha := fourthMoment_affine_self (expectationLinear volume (weight s 1))
    (expectation_one volume (weight s 1) (weight_pos s 1)) scalarMark (-s) s
  change fourthMoment (expectation volume (weight s 1)) (thermalMismatchMark s)
    (thermalMismatchMark s) (thermalMismatchMark s) (thermalMismatchMark s)=
      (-s)^4*fourthCumulant volume (weight s 1) scalarMark scalarMark scalarMark scalarMark at ha
  rw [ha,abs_mul,abs_pow,abs_neg,abs_of_nonneg hs] at h
  apply h.trans
  dsimp [thermalFourthConstant]
  ring_nf
  exact le_rfl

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

/-- A genuine third radial derivative bounded before every nonnegative
kernel parameter. Only the distance from the zero center remains. -/
theorem abs_thirdDeriv_radialRemainder_uniform_le {s r : ℝ} (hs : 0≤s) (hr : 0<r) :
    |deriv (deriv (deriv (SU2WilsonAveragedNormalizer.radialRemainder s))) r|≤
      thermalThirdConstant/r^3 := by
  rw [(hasDerivAt_radialRemainder_second s r).deriv, abs_mul,
    abs_of_nonneg (pow_nonneg hs 3)]
  apply (le_div_iff₀ (pow_pos hr 3)).2
  calc
    s^3*|thirdCumulant volume (weight (s*r) 1) scalarMark scalarMark scalarMark| *r^3=
        (s*r)^3*|thirdCumulant volume (weight (s*r) 1) scalarMark scalarMark scalarMark| := by ring
    _ ≤ thermalThirdConstant := thermal_scaled_thirdCumulant_le (mul_nonneg hs hr.le)

/-- A genuine fourth radial derivative, with the same uniformity and all
three covariance pairings in its fourth cumulant. -/
theorem abs_fourthDeriv_radialRemainder_uniform_le {s r : ℝ} (hs : 0≤s) (hr : 0<r) :
    |deriv (deriv (deriv (deriv (SU2WilsonAveragedNormalizer.radialRemainder s)))) r|≤
      thermalFourthConstant/r^4 := by
  rw [(hasDerivAt_radialRemainder_third s r).deriv, abs_mul,
    abs_of_nonneg (pow_nonneg hs 4)]
  apply (le_div_iff₀ (pow_pos hr 4)).2
  calc
    s^4*|fourthCumulant volume (weight (s*r) 1) scalarMark scalarMark scalarMark scalarMark| *r^4=
        (s*r)^4*|fourthCumulant volume (weight (s*r) 1) scalarMark scalarMark scalarMark scalarMark| := by ring
    _ ≤ thermalFourthConstant := thermal_scaled_fourthCumulant_le (mul_nonneg hs hr.le)

theorem abs_thirdDeriv_radialRemainder_uniform_le_half {s r : ℝ}
    (hs : 0≤s) (hr : 1/2≤r) :
    |deriv (deriv (deriv (SU2WilsonAveragedNormalizer.radialRemainder s))) r|≤
      8*thermalThirdConstant := by
  have hr0 : 0<r := by linarith
  apply (abs_thirdDeriv_radialRemainder_uniform_le hs hr0).trans
  apply (div_le_iff₀ (pow_pos hr0 3)).2
  have hc : 0≤thermalThirdConstant := by unfold thermalThirdConstant; positivity
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hr 3
  norm_num at hp
  nlinarith [mul_nonneg hc (sub_nonneg.mpr hp)]

theorem abs_fourthDeriv_radialRemainder_uniform_le_half {s r : ℝ}
    (hs : 0≤s) (hr : 1/2≤r) :
    |deriv (deriv (deriv (deriv (SU2WilsonAveragedNormalizer.radialRemainder s)))) r|≤
      16*thermalFourthConstant := by
  have hr0 : 0<r := by linarith
  apply (abs_fourthDeriv_radialRemainder_uniform_le hs hr0).trans
  apply (div_le_iff₀ (pow_pos hr0 4)).2
  have hc : 0≤thermalFourthConstant := by unfold thermalFourthConstant; positivity
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) hr 4
  norm_num at hp
  nlinarith [mul_nonneg hc (sub_nonneg.mpr hp)]

end SU2Radial
end Mettapedia.QuantumTheory.YangMills.WilsonCumulantVariance
