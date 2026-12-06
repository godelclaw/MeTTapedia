import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedNormalizerHessian
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedJets

/-!
# Influence of the normalized outgoing SU(2) link kernel

The one-link expectation changes by at most twice the chord Lipschitz
constant times the center displacement divided by the smaller center
length, above a fixed length floor. The radial estimate uses the
thermal defect and variance of the actual normalized Haar law.
Endpoint Haar covariance gives the angular estimate.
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
