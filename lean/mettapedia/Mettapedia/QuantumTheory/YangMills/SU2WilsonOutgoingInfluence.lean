import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedNormalizerHessian
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedJets
import Mathlib.Analysis.Convex.Integral

/-!
# Influence of the normalized outgoing SU(2) link kernel

The one-link expectation changes by at most twice the chord Lipschitz
constant times the center displacement divided by the smaller center
length, above a fixed length floor. The radial estimate uses the
thermal defect and variance of the actual normalized Haar law.
Endpoint Haar covariance gives the angular estimate.

A continuous tilt with a linear plus quadratic chord envelope also
admits a normalized thermal comparison. This allows sources involving
ordered products of several link variables. An additive allowance can
pay a bounded source change at a small path mean.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open MeasureTheory
open scoped Quaternion InnerProductSpace Topology

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonOutgoingInfluence

open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open SU2WilsonAveragedHessian SU2WilsonAveragedNormalizerHessian
open SU2WilsonBlockIntegration.Thermal
open SU2WilsonAveragedJets (polar quaternion_polar)

/-- The kernel converts the full field in the exponent into a normalized expectation. -/
def linkExpectation (f : C(SU2, ℝ)) (h : ℍ) : ℝ :=
  ∫ v : SU2, f v * rho 1 h v

private lemma integrable_continuous {f : SU2 → ℝ} (hf : Continuous f) :
    Integrable f volume :=
  CompactTransferGap.IntegralKernel.integrable_continuous_fun _ hf

private def radialDensity (r : ℝ) (v : SU2) : ℝ :=
  Real.exp (r * scalar v) / radialZ r 1

@[fun_prop] private lemma continuous_radialDensity (r : ℝ) : Continuous (radialDensity r) := by
  unfold radialDensity
  fun_prop

private lemma radialDensity_eq (r : ℝ) (v : SU2) :
    radialDensity r v = rho 1 (r • (1 : ℍ)) v := by
  simp only [radialDensity, rho, weight, ContinuousMap.coe_mk, pairing, inner_smul_right,
    inner_right_one, ← scalar_eq_quaternion_re, one_mul]
  rw [← show radialZ 1 r = Z 1 (r • (1 : ℍ)) from rfl, radialZ_scale 1 r, one_mul]

private lemma radialDensity_integral (r : ℝ) : (∫ v : SU2, radialDensity r v) = 1 := by
  simp only [radialDensity_eq, integral_rho]

private lemma radialDensity_nonneg (r : ℝ) (v : SU2) : 0 ≤ radialDensity r v :=
  (div_pos (Real.exp_pos _) (radialZ_pos r 1)).le

private lemma scalar_radialDensity_integral (r : ℝ) :
    (∫ v : SU2, scalar v * radialDensity r v) = radialMean r 1 := by
  simp_rw [radialDensity, ← mul_div_assoc]
  simp only [integral_div, radialMean, radialMoment, mul_one]

private lemma radialDensity_chord_second (r : ℝ) :
    (∫ v : SU2, ‖quaternion v - 1‖ ^ 2 * radialDensity r v) =
      2 * (1 - radialMean r 1) := by
  have h (v : SU2) :
      ‖quaternion v - 1‖ ^ 2 = 2 * (1 - scalar v) := by
    rw [norm_sub_sq_real, norm_quaternion, norm_one, inner_right_one, scalar_eq_quaternion_re]
    ring
  simp_rw [h, mul_assoc, sub_mul, one_mul]
  rw [integral_const_mul,
    integral_sub (integrable_continuous (by fun_prop)) (integrable_continuous (by fun_prop)),
    radialDensity_integral, scalar_radialDensity_integral]

private lemma radialDensity_centered_second (r : ℝ) :
    (∫ v : SU2, (scalar v - radialMean r 1) ^ 2 * radialDensity r v) = radialVariance r := by
  simp_rw [radialDensity, ← mul_div_assoc]
  rw [integral_div, normalized_square]
  unfold radialVariance
  ring

private def radialExpectation (f : C(SU2, ℝ)) (r : ℝ) : ℝ :=
  ∫ v : SU2, f v * radialDensity r v

private lemma radialExpectation_eq (f : C(SU2, ℝ)) (r : ℝ) :
    radialExpectation f r = linkExpectation f (r • (1 : ℍ)) := by
  simp only [radialExpectation, radialDensity_eq, linkExpectation]

private lemma radialNumerator_hasDerivAt (f : C(SU2, ℝ)) (r : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ v : SU2, f v * Real.exp (t * scalar v))
      (∫ v : SU2, f v * scalar v * Real.exp (r * scalar v)) r := by
  have h (t : ℝ) (v : SU2) :
      HasDerivAt (fun x : ℝ => f v * Real.exp (x * scalar v))
        (f v * scalar v * Real.exp (t * scalar v)) t := by
    simpa only [id_eq, one_mul, mul_assoc, mul_comm, mul_left_comm] using
      (((hasDerivAt_id t).mul_const (scalar v)).exp.const_mul (f v))
  exact Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous
    (volume : Measure SU2) _ _ (by fun_prop) (by fun_prop) h r

private lemma radialExpectation_hasDerivAt (f : C(SU2, ℝ)) (r : ℝ) :
    HasDerivAt (radialExpectation f)
      (∫ v : SU2, (f v - f 1) * (scalar v - radialMean r 1) * radialDensity r v) r := by
  have hZ : HasDerivAt (fun t : ℝ => radialZ t 1) (radialMoment r 1) r := by
    have H : radialZ 1 = fun t : ℝ => radialZ t 1 := by
      funext t
      rw [radialZ_scale, one_mul]
    simpa only [H, radialMoment, one_mul, mul_one] using (hasDerivAt_radialZ 1 r)
  have hd := (radialNumerator_hasDerivAt f r).div hZ (radialZ_pos r 1).ne'
  have he : radialExpectation f = fun t : ℝ =>
      (∫ v : SU2, f v * Real.exp (t * scalar v)) / radialZ t 1 := by
    funext t
    unfold radialExpectation radialDensity
    simp_rw [← mul_div_assoc]
    rw [integral_div]
  have hvalue :
      (∫ v : SU2, (f v - f 1) * (scalar v - radialMean r 1) * radialDensity r v) =
        ((∫ v : SU2, f v * scalar v * Real.exp (r * scalar v)) * radialZ r 1 -
          (∫ v : SU2, f v * Real.exp (r * scalar v)) * radialMoment r 1) /
            (radialZ r 1) ^ 2 := by
    have hterm (v : SU2) :
        (f v - f 1) * (scalar v - radialMean r 1) * radialDensity r v =
          f v * scalar v * radialDensity r v -
          radialMean r 1 * (f v * radialDensity r v) -
          f 1 * (scalar v * radialDensity r v) +
          (f 1 * radialMean r 1) * radialDensity r v := by ring
    simp_rw [hterm]
    rw [integral_add (integrable_continuous (by fun_prop)) (integrable_continuous (by fun_prop)),
      integral_sub (integrable_continuous (by fun_prop)) (integrable_continuous (by fun_prop)),
      integral_sub (integrable_continuous (by fun_prop)) (integrable_continuous (by fun_prop))]
    simp only [integral_const_mul, radialDensity_integral, scalar_radialDensity_integral, mul_one]
    simp_rw [radialDensity, ← mul_div_assoc, integral_div]
    unfold radialMean
    field_simp [(radialZ_pos r 1).ne']
    simp_rw [show ∀ v : SU2, scalar v * r = r * scalar v from fun v => mul_comm _ _]
    ring
  rwa [he, hvalue]

private lemma radialExpectation_deriv_le {r L : ℝ} (hr : 1664 ≤ r) (hL : 0 ≤ L)
    (f : C(SU2, ℝ))
    (hf : ∀ v w, |f v - f w| ≤ L * ‖quaternion v - quaternion w‖) :
    |deriv (radialExpectation f) r| ≤ L / r := by
  have hr0 : 0 < r := by linarith
  rw [(radialExpectation_hasDerivAt f r).deriv]
  have hp (v : SU2) :
      |(f v - f 1) * (scalar v - radialMean r 1) * radialDensity r v| ≤
        L * (‖quaternion v - 1‖ ^ 2 / 32 + 8 * (scalar v - radialMean r 1) ^ 2) *
          radialDensity r v := by
    have hb := hf v 1
    rw [quaternion_one] at hb
    rw [abs_mul, abs_mul, abs_of_nonneg (radialDensity_nonneg r v)]
    apply mul_le_mul_of_nonneg_right _ (radialDensity_nonneg r v)
    calc
      _ ≤ (L * ‖quaternion v - 1‖) * |scalar v - radialMean r 1| :=
        mul_le_mul_of_nonneg_right hb (abs_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hL
        have hsq := sq_nonneg (‖quaternion v - 1‖ - 16 * |scalar v - radialMean r 1|)
        rw [sub_sq, mul_pow, sq_abs] at hsq
        nlinarith only [hsq]
  calc
    _ ≤ ∫ v : SU2, L * (‖quaternion v - 1‖ ^ 2 / 32 +
        8 * (scalar v - radialMean r 1) ^ 2) * radialDensity r v := by
      exact abs_integral_le_integral_abs.trans
        (integral_mono (integrable_continuous (by fun_prop)) (integrable_continuous (by fun_prop)) hp)
    _ = L * (2 * (1 - radialMean r 1) / 32 + 8 * radialVariance r) := by
      have hterm v :
          (‖quaternion v - 1‖ ^ 2 / 32 + 8 * (scalar v - radialMean r 1) ^ 2) *
            radialDensity r v =
          (‖quaternion v - 1‖ ^ 2 * radialDensity r v) / 32 +
            8 * ((scalar v - radialMean r 1) ^ 2 * radialDensity r v) := by ring
      simp_rw [mul_assoc, hterm]
      rw [integral_const_mul,
        integral_add (integrable_continuous (by fun_prop)) (integrable_continuous (by fun_prop)),
        integral_div, integral_const_mul, radialDensity_chord_second, radialDensity_centered_second]
    _ ≤ L / r := by
      rw [show L / r = L * (1 / r) by ring]
      refine mul_le_mul_of_nonneg_left ((le_div_iff₀ hr0).mpr ?_) hL
      have hvar : r * radialVariance r ≤ 1 / 16 := by
        have h := scaled_radialVariance_le hr0.le
        have h0 := radialVariance_nonneg r
        have hc := mul_le_mul_of_nonneg_right hr (mul_nonneg hr0.le h0)
        nlinarith only [h, hc]
      nlinarith only [normalizer_coefficient_le hr0.le, hvar]

private lemma radialExpectation_sub_le {r t m L : ℝ} (hm : 1664 ≤ m)
    (hr : m ≤ r) (ht : m ≤ t) (hL : 0 ≤ L) (f : C(SU2, ℝ))
    (hf : ∀ v w, |f v - f w| ≤ L * ‖quaternion v - quaternion w‖) :
    |radialExpectation f r - radialExpectation f t| ≤ (L / m) * |r - t| := by
  have hm0 : 0 < m := by linarith
  have h := (convex_Ici m).norm_image_sub_le_of_norm_deriv_le
    (f := radialExpectation f)
    (fun x _ => (radialExpectation_hasDerivAt f x).differentiableAt)
    (fun x hx => by
      rw [Real.norm_eq_abs]
      exact (radialExpectation_deriv_le (hm.trans hx) hL f hf).trans
        (div_le_div_of_nonneg_left hL hm0 hx)) ht hr
  simpa only [Real.norm_eq_abs] using h

private def rotateTest (a : SU2) (f : C(SU2, ℝ)) : C(SU2, ℝ) :=
  ⟨fun v => f (a * v), f.continuous.comp (continuous_const.mul continuous_id)⟩

private lemma rotateTest_lipschitz (a : SU2) {L : ℝ} (f : C(SU2, ℝ))
    (hf : ∀ v w, |f v - f w| ≤ L * ‖quaternion v - quaternion w‖) :
    ∀ v w, |rotateTest a f v - rotateTest a f w| ≤ L * ‖quaternion v - quaternion w‖ := by
  intro v w
  have h := hf (a * v) (a * w)
  simpa only [rotateTest, ContinuousMap.coe_mk, quaternion_mul, ← mul_sub,
    norm_mul, norm_quaternion, one_mul] using h

private lemma linkExpectation_polar {h : ℍ} (hh : h ≠ 0) (f : C(SU2, ℝ)) :
    linkExpectation f h = radialExpectation (rotateTest (polar h) f) ‖h‖ := by
  have hframe : frame (polar h) 1 (‖h‖ • (1 : ℍ)) = h := by
    simp only [frame_apply, quaternion_one, inv_one, mul_one, mul_smul_comm,
      quaternion_polar hh, smul_smul]
    rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hh), one_smul]
  rw [radialExpectation_eq]
  unfold linkExpectation
  rw [← integral_mul_left_eq_self (fun v => f v * rho 1 h v) (polar h)]
  congr 1
  funext v
  have hcov := rho_frame 1 (polar h) 1 v (‖h‖ • (1 : ℍ))
  simpa only [rotateTest, ContinuousMap.coe_mk, hframe, inv_one, mul_one] using
    congrArg (fun x => f (polar h * v) * x) hcov

private lemma radialExpectation_rotate_le (r : ℝ) (a b : SU2) {L : ℝ} (f : C(SU2, ℝ))
    (hf : ∀ v w, |f v - f w| ≤ L * ‖quaternion v - quaternion w‖) :
    |radialExpectation (rotateTest a f) r - radialExpectation (rotateTest b f) r| ≤
      L * ‖quaternion a - quaternion b‖ := by
  unfold radialExpectation
  rw [← integral_sub (integrable_continuous (by fun_prop)) (integrable_continuous (by fun_prop))]
  have h v : |rotateTest a f v * radialDensity r v - rotateTest b f v * radialDensity r v| ≤
      (L * ‖quaternion a - quaternion b‖) * radialDensity r v := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (radialDensity_nonneg r v)]
    apply mul_le_mul_of_nonneg_right _ (radialDensity_nonneg r v)
    simpa only [rotateTest, ContinuousMap.coe_mk, quaternion_mul, ← sub_mul,
      norm_mul, norm_quaternion, mul_one] using hf (a * v) (b * v)
  refine abs_integral_le_integral_abs.trans ?_
  simpa only [integral_const_mul, radialDensity_integral, mul_one] using
    integral_mono (integrable_continuous (by fun_prop)) (integrable_continuous (by fun_prop)) h

lemma polar_chord_le {q r : ℍ} {m : ℝ} (hm : 0 < m)
    (hq : m ≤ ‖q‖) (hr : m ≤ ‖r‖) :
    ‖quaternion (polar q) - quaternion (polar r)‖ ≤ ‖q - r‖ / m := by
  have hq0 : q ≠ 0 := norm_ne_zero_iff.mp (hm.trans_le hq).ne'
  have hr0 : r ≠ 0 := norm_ne_zero_iff.mp (hm.trans_le hr).ne'
  have hscale {x : ℍ} (hx : x ≠ 0) : ‖x‖ • quaternion (polar x) = x := by
    rw [quaternion_polar hx, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
  have hsq : ‖q - r‖ ^ 2 = (‖q‖ - ‖r‖) ^ 2 +
      ‖q‖ * ‖r‖ * ‖quaternion (polar q) - quaternion (polar r)‖ ^ 2 := by
    conv_lhs => rw [← hscale hq0, ← hscale hr0]
    simp only [norm_sub_sq_real, norm_smul, norm_quaternion, mul_one,
      real_inner_smul_left, real_inner_smul_right, one_pow, Real.norm_eq_abs, abs_norm]
    ring
  have hb := mul_le_mul hq hr hm.le (norm_nonneg q)
  have hc := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖quaternion (polar q) - quaternion (polar r)‖)
  apply (le_div_iff₀ hm).mpr
  apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) hm.le) (norm_nonneg _)).mp
  nlinarith only [hsq, hc, sq_nonneg (‖q‖ - ‖r‖)]

/-- Thermal squared chord to the direction of the full exponent center. -/
theorem integral_chord_sq_le {h : ℍ} (hh : h ≠ 0) :
    (∫ v : SU2, ‖quaternion v - quaternion (polar h)‖ ^ 2 * rho 1 h v) ≤
      16 / ‖h‖ := by
  let f : C(SU2, ℝ) :=
    ⟨fun v => ‖quaternion v - quaternion (polar h)‖ ^ 2, by fun_prop⟩
  change linkExpectation f h ≤ _
  rw [linkExpectation_polar hh, radialExpectation]
  have he (v : SU2) : rotateTest (polar h) f v = ‖quaternion v - 1‖ ^ 2 := by
    change ‖quaternion (polar h * v) - quaternion (polar h)‖ ^ 2 = _
    have hdiff : quaternion (polar h) * quaternion v - quaternion (polar h) =
        quaternion (polar h) * (quaternion v - 1) := by simp only [mul_sub, mul_one]
    rw [quaternion_mul, hdiff, norm_mul, norm_quaternion, one_mul]
  simp_rw [he]
  rw [radialDensity_chord_second]
  apply (le_div_iff₀ (norm_pos_iff.mpr hh)).mpr
  nlinarith only [normalizer_coefficient_le (norm_nonneg h)]

section TiltedThermal

open WilsonBlockElimination

/-- The actual one-link Haar weight with a continuous added source. -/
def chordTiltWeight (a β : ℝ) (q : SU2) (P : C(SU2, ℝ)) : C(SU2, ℝ) :=
  ⟨fun v => Real.exp (-(a * β) * ‖quaternion v - quaternion q‖ ^ 2 + P v), by fun_prop⟩

lemma chordTiltWeight_pos (a β : ℝ) (q : SU2) (P : C(SU2, ℝ)) (v : SU2) :
    0 < chordTiltWeight a β q P v := Real.exp_pos _

private lemma continuous_tilted_rho (s : ℝ) (M : ℍ) (P : C(SU2, ℝ)) :
    Continuous (fun v => Real.exp (P v) * rho s M v) := by
  have h : Continuous (fun v : SU2 => ((s, M), v)) := continuous_const.prodMk continuous_id
  exact (Real.continuous_exp.comp P.continuous).mul (continuous_rho.comp h)

/-- Conditioning a width-four link kernel with an added source gives the
chord weight, with both normalizations accounted for. -/
theorem expectation_tilted_rho_eq_chordTilt (β : ℝ) (M : ℍ) (P F : C(SU2, ℝ)) :
    expectation (volume : Measure SU2)
      ⟨fun v => Real.exp (P v) * rho (4 * β) M v, continuous_tilted_rho _ _ _⟩ F =
    expectation (volume : Measure SU2) (chordTiltWeight (2 * ‖M‖) β (polar M) P) F := by
  let c := Real.exp (4 * β * ‖M‖) / Z (4 * β) M
  have hW : (⟨fun v => Real.exp (P v) * rho (4 * β) M v,
      continuous_tilted_rho _ _ _⟩ : C(SU2, ℝ)) =
      c • chordTiltWeight (2 * ‖M‖) β (polar M) P := by
    ext v
    have he : 4 * β * pairing v M = 4 * β * ‖M‖ -
        (2 * ‖M‖ * β) * ‖quaternion v - quaternion (polar M)‖ ^ 2 := by
      rw [show pairing v M = ‖M‖ - (‖M‖ / 2) * ‖quaternion v - quaternion (polar M)‖ ^ 2 by
        linarith only [SU2WilsonAveragedJets.soft_link_identity v M]]
      ring
    change Real.exp (P v) * (Real.exp (4 * β * pairing v M) / Z (4 * β) M) =
      c * Real.exp (-(2 * ‖M‖ * β) * ‖quaternion v - quaternion (polar M)‖ ^ 2 + P v)
    rw [he, ← mul_div_assoc, ← Real.exp_add]
    dsimp [c]
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    ring
  rw [hW, expectation_smul_density volume _ _ (div_pos (Real.exp_pos _) (Z_pos _ _)).ne']

/-- A chord weight has the radial Wilson partition at twice its coefficient. -/
lemma integral_chord_eq_laplace (a : ℝ) (q : SU2) :
    (∫ v : SU2, Real.exp (-a * ‖quaternion v - quaternion q‖ ^ 2)) = laplace (2 * a) := by
  rw [← integral_mul_left_eq_self (μ := (volume : Measure SU2))
    (fun v => Real.exp (-a * ‖quaternion v - quaternion q‖ ^ 2)) q]
  have h (v : SU2) : quaternion (q * v) - quaternion q = quaternion q * (quaternion v - 1) := by
    rw [quaternion_mul, mul_sub, mul_one]
  simp_rw [h, norm_mul, norm_quaternion, one_mul, norm_quaternion_sub_one_sq]
  unfold laplace
  congr 1
  funext v
  congr 1
  ring

/-- Normalized Haar exponential moment for a nonlinear source envelope.
The numerator and denominator use the same source, including its value at
the center. The constant in the bound is independent of the center and tilt. -/
theorem chordTilt_exponential_moment_le_of_additive_bound {a β b c : ℝ}
    (ha : 1 ≤ a) (hβ : 0 < β)
    (q : SU2) (P : C(SU2, ℝ))
    (hP : ∀ v, |P v - P q| ≤ β *
      (b * ‖quaternion v - quaternion q‖ + ‖quaternion v - quaternion q‖ ^ 2 / 8 + c)) :
    expectation (volume : Measure SU2) (chordTiltWeight a β q P)
      ⟨fun v => Real.exp (β * ‖quaternion v - quaternion q‖ ^ 2 / 4), by fun_prop⟩ ≤
      Real.exp (8 * Real.log (5 / 2) + 4 * β * b ^ 2 + 2 * β * c) := by
  let d (v : SU2) := ‖quaternion v - quaternion q‖
  have hd : Continuous d := by dsimp [d]; fun_prop
  have hs (v : SU2) : |P v - P q| ≤ β * (d v ^ 2 / 4 + 2 * b ^ 2 + c) := by
    apply (hP v).trans
    apply mul_le_mul_of_nonneg_left _ hβ.le
    nlinarith only [sq_nonneg (d v - 4 * b)]
  let x := (a - 1 / 2) * β
  let y := (a + 1 / 4) * β
  let upper := P q + β * (2 * b ^ 2 + c)
  let lower := P q - β * (2 * b ^ 2 + c)
  have hx : 0 < x := mul_pos (by linarith only [ha]) hβ
  have hxy : x ≤ y := by
    dsimp [x, y]
    linarith only [hβ]
  have hscale : 2 * y / (2 * x) ≤ 5 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * x)).mpr
    dsimp [x, y]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) hβ.le]
  have hnum :
      (∫ v : SU2, Real.exp (β * d v ^ 2 / 4) * chordTiltWeight a β q P v) ≤
        Real.exp upper * laplace (2 * x) := by
    rw [← integral_chord_eq_laplace x q, ← integral_const_mul]
    refine integral_mono (integrable_continuous (by fun_prop)) (integrable_continuous ?_) ?_
    · change Continuous (fun v => Real.exp upper * Real.exp (-x * d v ^ 2))
      fun_prop
    intro v
    change Real.exp (β * d v ^ 2 / 4) * Real.exp (-(a * β) * d v ^ 2 + P v) ≤
      Real.exp upper * Real.exp (-x * d v ^ 2)
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [x, upper]
    linarith only [(abs_le.mp (hs v)).2]
  have hden : Real.exp lower * laplace (2 * y) ≤ ∫ v : SU2, chordTiltWeight a β q P v := by
    rw [← integral_chord_eq_laplace y q, ← integral_const_mul]
    refine integral_mono (integrable_continuous ?_)
      (integrable_continuous (chordTiltWeight a β q P).continuous) ?_
    · change Continuous (fun v => Real.exp lower * Real.exp (-y * d v ^ 2))
      fun_prop
    intro v
    change Real.exp lower * Real.exp (-y * d v ^ 2) ≤ Real.exp (-(a * β) * d v ^ 2 + P v)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [y, lower]
    linarith only [(abs_le.mp (hs v)).1]
  have hratio : laplace (2 * x) ≤ (5 / 2 : ℝ) ^ 8 * laplace (2 * y) :=
    (laplace_le_ratio_pow_mul (by positivity : 0 < 2 * x)
      (mul_le_mul_of_nonneg_left hxy (by norm_num))).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hscale 8) (laplace_pos _).le)
  have hp : (5 / 2 : ℝ) ^ 8 = Real.exp (8 * Real.log (5 / 2)) := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 5 / 2), ← Real.exp_nat_mul]
    norm_num
  calc
    _ ≤ (Real.exp upper * laplace (2 * x)) / (Real.exp lower * laplace (2 * y)) := by
      unfold expectation
      simp_rw [mul_comm (chordTiltWeight a β q P _)]
      apply div_le_div₀
        (mul_pos (Real.exp_pos _) (laplace_pos _)).le
        hnum (mul_pos (Real.exp_pos _) (laplace_pos _)) hden
    _ ≤ (Real.exp upper * ((5 / 2 : ℝ) ^ 8 * laplace (2 * y))) /
        (Real.exp lower * laplace (2 * y)) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (Real.exp_pos _).le)
        (mul_pos (Real.exp_pos _) (laplace_pos _)).le
    _ = _ := by
      rw [hp, ← mul_assoc, ← Real.exp_add, mul_div_mul_right _ _ (laplace_pos _).ne', ← Real.exp_sub]
      congr 1
      dsimp [upper, lower]
      ring

/-- Normalized exponential moment with a linear and quadratic source bound. -/
theorem chordTilt_exponential_moment_le {a β b : ℝ} (ha : 1 ≤ a) (hβ : 0 < β)
    (q : SU2) (P : C(SU2, ℝ))
    (hP : ∀ v, |P v - P q| ≤ β *
      (b * ‖quaternion v - quaternion q‖ + ‖quaternion v - quaternion q‖ ^ 2 / 8)) :
    expectation (volume : Measure SU2) (chordTiltWeight a β q P)
      ⟨fun v => Real.exp (β * ‖quaternion v - quaternion q‖ ^ 2 / 4), by fun_prop⟩ ≤
      Real.exp (8 * Real.log (5 / 2) + 4 * β * b ^ 2) := by
  simpa only [add_zero, mul_zero] using
    chordTilt_exponential_moment_le_of_additive_bound (c := 0) ha hβ q P
      (fun v => by simpa only [add_zero] using hP v)

/-- The thermal second moment retains the additive source allowance. -/
theorem chordTilt_scaled_chord_sq_le_of_additive_bound {a β b c : ℝ}
    (ha : 1 ≤ a) (hβ : 0 < β)
    (q : SU2) (P : C(SU2, ℝ))
    (hP : ∀ v, |P v - P q| ≤ β *
      (b * ‖quaternion v - quaternion q‖ + ‖quaternion v - quaternion q‖ ^ 2 / 8 + c)) :
    β * expectation (volume : Measure SU2) (chordTiltWeight a β q P)
      ⟨fun v => ‖quaternion v - quaternion q‖ ^ 2, by fun_prop⟩ ≤
      32 * Real.log (5 / 2) + 16 * β * b ^ 2 + 8 * β * c := by
  let W := chordTiltWeight a β q P
  let μ := normalizedLaw (volume : Measure SU2) W
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedLaw volume W
    (chordTiltWeight_pos a β q P)
  let F : C(SU2, ℝ) := ⟨fun v => ‖quaternion v - quaternion q‖ ^ 2, by fun_prop⟩
  let G : C(SU2, ℝ) := ⟨fun v => Real.exp (β * F v / 4), by fun_prop⟩
  have hi : Integrable (fun v => β * F v / 4) μ :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have he : Integrable (fun v => Real.exp (β * F v / 4)) μ :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop)
  have h := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall (fun _ => Set.mem_univ _)) hi he
  change Real.exp (∫ v, β * F v / 4 ∂μ) ≤ ∫ v, G v ∂μ at h
  rw [integral_normalizedLaw volume W (chordTiltWeight_pos a β q P) G] at h
  have hmean := Real.exp_le_exp.mp
    (h.trans (chordTilt_exponential_moment_le_of_additive_bound ha hβ q P hP))
  rw [integral_div, integral_const_mul,
    integral_normalizedLaw volume W (chordTiltWeight_pos a β q P) F] at hmean
  linarith only [hmean]

/-- The same normalized Haar law bounds the thermal second moment. -/
theorem chordTilt_scaled_chord_sq_le {a β b : ℝ} (ha : 1 ≤ a) (hβ : 0 < β)
    (q : SU2) (P : C(SU2, ℝ))
    (hP : ∀ v, |P v - P q| ≤ β *
      (b * ‖quaternion v - quaternion q‖ + ‖quaternion v - quaternion q‖ ^ 2 / 8)) :
    β * expectation (volume : Measure SU2) (chordTiltWeight a β q P)
      ⟨fun v => ‖quaternion v - quaternion q‖ ^ 2, by fun_prop⟩ ≤
      32 * Real.log (5 / 2) + 16 * β * b ^ 2 := by
  simpa only [add_zero, mul_zero] using
    chordTilt_scaled_chord_sq_le_of_additive_bound (c := 0) ha hβ q P
      (fun v => by simpa only [add_zero] using hP v)

/-- Changing the one-link sampling law costs at most the source oscillation. -/
theorem integral_exp_le_of_oscillation (μ ν : Measure SU2)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (P : C(SU2, ℝ)) {c : ℝ}
    (hP : ∀ v w, P v - P w ≤ c) :
    (∫ v, Real.exp (P v) ∂μ) ≤ Real.exp c * ∫ w, Real.exp (P w) ∂ν := by
  have h (w : SU2) : (∫ v, Real.exp (P v) ∂μ) ≤ Real.exp c * Real.exp (P w) := by
    calc
      _ ≤ ∫ _ : SU2, Real.exp c * Real.exp (P w) ∂μ := by
        apply integral_mono
          (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop))
          (integrable_const _)
        intro v
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [hP v w])
      _ = _ := by simp
  calc
    _ = ∫ _ : SU2, (∫ v, Real.exp (P v) ∂μ) ∂ν := by simp
    _ ≤ ∫ w, Real.exp c * Real.exp (P w) ∂ν :=
      integral_mono (integrable_const _)
        (CompactTransferGap.IntegralKernel.integrable_continuous_fun _ (by fun_prop)) h
    _ = _ := integral_const_mul _ _

private lemma hasDerivAt_log_center_partition (s : ℝ) (M A : ℍ)
    (W : C(SU2, ℝ)) (hW : ∀ v, 0 < W v) (r : ℝ) :
    HasDerivAt (fun t => Real.log (∫ v : SU2, W v * weight s (M + t • A) v))
      (s * expectation volume (W * weight s (M + r • A))
        ⟨fun v => pairing v A, by unfold pairing; fun_prop⟩) r := by
  have hpair (t : ℝ) (v : SU2) : s * pairing v (M + t • A) =
      s * pairing v M + t * (s * pairing v A) := by
    rw [pairing, inner_add_right, real_inner_smul_right]
    unfold pairing
    ring
  have h (t : ℝ) (v : SU2) :
      HasDerivAt (fun x : ℝ => W v * weight s (M + x • A) v)
        (s * (W v * weight s (M + t • A) v * pairing v A)) t := by
    have hd := ((((hasDerivAt_id t).mul_const (s * pairing v A)).const_add
      (s * pairing v M)).exp).const_mul (W v)
    simpa only [weight, ContinuousMap.coe_mk, hpair, id_eq, one_mul, add_comm,
      mul_assoc, mul_left_comm, mul_comm] using hd
  have hi := Mettapedia.Analysis.CompactMeanContinuousRate.hasDerivAt_integral_of_continuous
    (volume : Measure SU2)
    (fun t v => W v * weight s (M + t • A) v)
    (fun t v => s * (W v * weight s (M + t • A) v * pairing v A))
    (by
      change Continuous (fun p : ℝ × SU2 => W p.2 * Real.exp (s * pairing p.2 (M + p.1 • A)))
      fun_prop)
    (by
      change Continuous (fun p : ℝ × SU2 =>
        s * (W p.2 * Real.exp (s * pairing p.2 (M + p.1 • A)) * pairing p.2 A))
      fun_prop) h r
  have hpos : 0 < ∫ v : SU2, W v * weight s (M + r • A) v :=
    partition_pos volume (W * weight s (M + r • A))
      (fun v => mul_pos (hW v) (weight_pos _ _ _))
  simpa only [integral_const_mul, expectation, ContinuousMap.mul_apply, ContinuousMap.coe_mk,
    mul_div_assoc] using hi.log hpos.ne'

/-- Differentiating a normalized tilted kernel gives the difference of the
tilted and original scores, with the original Haar normalizer retained. -/
theorem hasDerivAt_log_rho_partition (s : ℝ) (M A : ℍ)
    (W : C(SU2, ℝ)) (hW : ∀ v, 0 < W v) (r : ℝ) :
    HasDerivAt (fun t => Real.log (∫ v : SU2, W v * rho s (M + t • A) v))
      (s * (expectation volume (W * weight s (M + r • A))
          ⟨fun v => pairing v A, by unfold pairing; fun_prop⟩ -
        expectation volume (weight s (M + r • A))
          ⟨fun v => pairing v A, by unfold pairing; fun_prop⟩)) r := by
  have hd := (hasDerivAt_log_center_partition s M A W hW r).sub
    (hasDerivAt_log_center_partition s M A 1 (fun _ => by simp) r)
  have he (t : ℝ) : Real.log (∫ v : SU2, W v * rho s (M + t • A) v) =
      Real.log (∫ v : SU2, W v * weight s (M + t • A) v) -
        Real.log (∫ v : SU2, (1 : C(SU2, ℝ)) v * weight s (M + t • A) v) := by
    simp_rw [rho, ← mul_div_assoc, integral_div, ContinuousMap.one_apply, one_mul]
    have hpos : 0 < ∫ v : SU2, W v * weight s (M + t • A) v :=
      partition_pos volume (W * weight s (M + t • A))
        (fun v => mul_pos (hW v) (weight_pos _ _ _))
    rw [Real.log_div hpos.ne' (Z_pos _ _).ne', Z]
  rw [show (fun t => Real.log (∫ v : SU2, W v * rho s (M + t • A) v)) =
      (fun t => Real.log (∫ v : SU2, W v * weight s (M + t • A) v)) -
        fun t => Real.log (∫ v : SU2, (1 : C(SU2, ℝ)) v * weight s (M + t • A) v) from
      funext he, mul_sub]
  simpa only [one_mul] using hd

end TiltedThermal

/-- A normalized Haar expectation is Lipschitz in the full exponent center at
large radii, with inverse-length gain. The test uses the quaternion chord. -/
theorem linkExpectation_sub_le {q r : ℍ} {m L : ℝ} (hm : 1664 ≤ m)
    (hq : m ≤ ‖q‖) (hr : m ≤ ‖r‖) (hL : 0 ≤ L) (f : C(SU2, ℝ))
    (hf : ∀ v w, |f v - f w| ≤ L * ‖quaternion v - quaternion w‖) :
    |linkExpectation f q - linkExpectation f r| ≤ (2 * L / m) * ‖q - r‖ := by
  have hm0 : 0 < m := by linarith
  rw [linkExpectation_polar (norm_ne_zero_iff.mp (hm0.trans_le hq).ne'),
    linkExpectation_polar (norm_ne_zero_iff.mp (hm0.trans_le hr).ne')]
  let F := rotateTest (polar q) f
  let G := rotateTest (polar r) f
  change |radialExpectation F ‖q‖ - radialExpectation G ‖r‖| ≤ _
  calc
    _ ≤ |radialExpectation F ‖q‖ - radialExpectation F ‖r‖| +
        |radialExpectation F ‖r‖ - radialExpectation G ‖r‖| := abs_sub_le _ _ _
    _ ≤ (L / m) * |‖q‖ - ‖r‖| +
        L * ‖quaternion (polar q) - quaternion (polar r)‖ :=
      add_le_add (radialExpectation_sub_le hm hq hr hL F (rotateTest_lipschitz _ f hf))
        (radialExpectation_rotate_le _ _ _ f hf)
    _ ≤ (L / m) * ‖q - r‖ + L * (‖q - r‖ / m) :=
      add_le_add (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le q r) (div_nonneg hL hm0.le))
        (mul_le_mul_of_nonneg_left (polar_chord_le hm0 hq hr) hL)
    _ = _ := by ring

/-- The outgoing Wilson width is four times the inverse coupling. Incident
retained source weights of sum at most one twelfth perturb its center
within a ball of radius one twelfth of the inverse coupling. -/
theorem regular_outgoing_site_sub_le {β L : ℝ} (hβ : 1024 ≤ β) {c p q : ℍ}
    (hc : 1 / 2 ≤ ‖c‖) (hp : ‖p‖ ≤ β / 12) (hq : ‖q‖ ≤ β / 12)
    (hL : 0 ≤ L) (f : C(SU2, ℝ))
    (hf : ∀ v w, |f v - f w| ≤ L * ‖quaternion v - quaternion w‖) :
    |linkExpectation f ((4 * β) • c + p) - linkExpectation f ((4 * β) • c + q)| ≤
      (24 * L / (23 * β)) * ‖p - q‖ := by
  have hβ0 : 0 < β := by linarith
  have hnorm (x : ℍ) (hx : ‖x‖ ≤ β / 12) :
      23 * β / 12 ≤ ‖(4 * β) • c + x‖ := by
    have h := norm_sub_norm_le ((4 * β) • c) (-x)
    rw [norm_neg, sub_neg_eq_add, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ 4 * β by positivity)] at h
    have h' := mul_le_mul_of_nonneg_left hc (show 0 ≤ 4 * β by positivity)
    linarith only [h, h', hx]
  have h := linkExpectation_sub_le (m := 23 * β / 12) (by linarith)
    (hnorm p hp) (hnorm q hq) hL f hf
  convert h using 1
  rw [add_sub_add_left_eq_sub]
  ring

/-- The positive curvature tilt in a one-link conditional subtracts the
weighted oriented staples from the original exponent center. -/
theorem outgoing_star_expectation_eq {ι : Type*} [Fintype ι]
    (β : ℝ) (c : ℍ) (θ : ι → ℝ) (staple : ι → SU2) (f : C(SU2, ℝ)) :
    let W := fun v : SU2 => rho (4 * β) c v *
      Real.exp (β * ∑ i, θ i * (1 - pairing v (quaternion (staple i))))
    (∫ v : SU2, f v * W v) / (∫ v : SU2, W v) =
      linkExpectation f ((4 * β) • c - β • ∑ i, θ i • quaternion (staple i)) := by
  let h : ℍ := (4 * β) • c - β • ∑ i, θ i • quaternion (staple i)
  let a := Real.exp (β * ∑ i, θ i) / Z (4 * β) c
  have ha : 0 < a := div_pos (Real.exp_pos _) (Z_pos _ _)
  have he (v : SU2) :
      rho (4 * β) c v * Real.exp (β * ∑ i, θ i * (1 - pairing v (quaternion (staple i)))) =
        a * weight 1 h v := by
    have hex :
        4 * β * pairing v c + β * ∑ i, θ i * (1 - pairing v (quaternion (staple i))) =
        β * (∑ i, θ i) + pairing v h := by
      simp only [h, pairing, inner_sub_right, inner_smul_right, inner_sum,
        mul_sub, mul_one, Finset.sum_sub_distrib]
      ring
    simp only [rho, weight, ContinuousMap.coe_mk, a, one_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_add, hex]
  dsimp only
  simp_rw [he, mul_left_comm _ a, integral_const_mul]
  change (a * ∫ v : SU2, f v * weight 1 h v) / (a * Z 1 h) = linkExpectation f h
  simp only [linkExpectation, rho, ← mul_div_assoc, integral_div]
  field_simp [ha.ne', (Z_pos 1 h).ne']

end Mettapedia.QuantumTheory.YangMills.SU2WilsonOutgoingInfluence
