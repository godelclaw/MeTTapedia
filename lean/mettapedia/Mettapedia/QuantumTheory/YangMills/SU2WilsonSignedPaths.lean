import Mettapedia.QuantumTheory.YangMills.SU2WilsonSourceEnvelope

/-!
# Changing the central signs of the paths of an SU(2) kernel

The signed comparison keeps both Haar denominators. When the average sign
is positive the price at full alignment is independent of the precision.
The variable part is proportional to the loss of length in the original
mean. No direction has to be chosen at a zero of either mean.
-/

set_option autoImplicit false
noncomputable section

open Finset
open scoped Quaternion RealInnerProductSpace

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonSignedPaths

open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates SU2WilsonAveragedKernel
open SU2WilsonAveragedClassical (Z_eq_radial pairing_one)
open SU2WilsonAveragedHessian SU2WilsonAveragedNormalizerHessian
open SU2WilsonAveragedThermalResponse (radialMean_nonneg)
open SU2WilsonSourceEnvelope (support)
open SU2WilsonForwardNoise (one_link square)

variable {s p : ℝ}

private lemma center_price (hs : 0 ≤ s) (hp : 0 < p) (hu : p ≤ 1) :
    Real.log (radialZ s p) - s*p + 3/2 * Real.log p ≤ Real.log (radialZ s 1) - s := by
  have h := one_link hp hu hs 1 1
  unfold rho square at h
  rw [Real.log_div (weight_pos _ _ _).ne' (Z_pos _ _).ne',
    Real.log_div (weight_pos _ _ _).ne' (Z_pos _ _).ne', Z_eq_radial s, Z_eq_radial (p*s)] at h
  simp only [weight, ContinuousMap.coe_mk, Real.log_exp, norm_one, pairing_one,
    quaternion_one, show (1:ℍ).re = 1 from rfl] at h
  rw [radialZ_scale s p, mul_comm s p]
  unfold radialZ
  linarith

private lemma shift_bound (hs : 0 ≤ s) {x y d : ℝ} (hx : 0 ≤ x)
    (hd : 0 ≤ d) (he : x - y ≤ d) :
    Real.log (radialZ s x) - Real.log (radialZ s y) ≤ s*d := by
  have h := mul_le_mul_of_nonneg_left he
    (mul_nonneg hs (radialMean_nonneg hs hx))
  linarith only [support hs x y, h, mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hs (radialMean_le_one s x)) hd]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Joint bounds for the even and odd parts control the signed radius. -/
theorem signed_energy {A C : E} (hadd : ‖A+C‖ ≤ 1+p) (hsub : ‖A-C‖ ≤ 1-p) :
    ‖A‖^2 + ‖C‖^2 ≤ 1 + p^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) hadd 2
  have g := pow_le_pow_left₀ (norm_nonneg _) hsub 2
  rw [norm_add_sq_real] at h
  rw [norm_sub_sq_real] at g
  linarith only [h, g]

theorem signed_radius {a : ℝ} (ha : 0 < a) (hp : |p| ≤ a)
    {A C : E} (hadd : ‖A+C‖ ≤ 1+p) (hsub : ‖A-C‖ ≤ 1-p) :
    ‖C‖ - a ≤ (1-‖A‖)/a := by
  apply (le_div_iff₀ ha).mpr
  linarith only [signed_energy hadd hsub, sq_le_sq' (abs_le.mp hp).1 (abs_le.mp hp).2,
    sq_nonneg (1-‖A‖), sq_nonneg (‖C‖-a)]

/-- A comparison radius lets the sign average vanish. -/
theorem log_ratio_aux (hs : 0 ≤ s) {a : ℝ} (ha : 0 < a) (hu' : a ≤ 1) (hp : |p| ≤ a)
    {A C : ℍ} (hu : ‖A‖ ≤ 1) (hadd : ‖A+C‖ ≤ 1+p) (hsub : ‖A-C‖ ≤ 1-p) (v : SU2) :
    Real.log (rho s A v) - Real.log (rho s C v) ≤
      -(3/2) * Real.log a + s*(a-p) + s*(1+a⁻¹)*(1-‖A‖) := by
  have h := shift_bound hs (norm_nonneg C) (div_nonneg (sub_nonneg.mpr hu) ha.le)
    (signed_radius ha hp hadd hsub)
  have g := shift_bound hs zero_le_one (sub_nonneg.mpr hu) (le_refl (1-‖A‖))
  have hm := mul_le_mul_of_nonneg_left ((abs_le.mp (abs_pairing_le v (A-C))).2.trans hsub) hs
  rw [pairing, inner_sub_right, ← pairing, ← pairing] at hm
  have hz := center_price hs ha hu'
  unfold rho
  rw [Real.log_div (weight_pos _ _ _).ne' (Z_pos _ _).ne',
    Real.log_div (weight_pos _ _ _).ne' (Z_pos _ _).ne',
    Z_eq_radial s A, Z_eq_radial s C]
  simp only [weight, ContinuousMap.coe_mk, Real.log_exp]
  rw [div_eq_mul_inv] at h
  unfold radialZ at h g hz
  linarith only [h, g, hm, hz]

variable {ι : Type*} {I : Finset ι} {w ε : ι → ℝ} {P : ι → ℍ}

private lemma convex_sum (hw : ∀ i ∈ I, 0 ≤ w i) (hP : ∀ i ∈ I, ‖P i‖ ≤ 1) :
    ‖∑ i ∈ I, w i • P i‖ ≤ ∑ i ∈ I, w i := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
  exact mul_le_of_le_one_right (hw i hi) (hP i hi)

/-- Use a fixed lower cutoff on the comparison radius when the
mean sign lies in the full interval from zero to one. -/
theorem uniform_ratio (hs : 0 ≤ s) {a : ℝ} (ha : 0 < a) (hu' : a ≤ 1) (hp : 0 ≤ p)
    {A C : ℍ} (hu : ‖A‖ ≤ 1) (hadd : ‖A+C‖ ≤ 1+p) (hsub : ‖A-C‖ ≤ 1-p) (v : SU2) :
    Real.log (rho s A v) - Real.log (rho s C v) ≤
      -(3/2) * Real.log a + s*a + s*(1+a⁻¹)*(1-‖A‖^2) := by
  have he : |p| ≤ max p a := by rw [abs_of_nonneg hp]; exact le_max_left ..
  have hp' : p ≤ 1 := by linarith [norm_nonneg (A-C)]
  refine (log_ratio_aux hs (ha.trans_le (le_max_right p a)) (max_le hp' hu')
    he hu hadd hsub v).trans (add_le_add (add_le_add ?_ ?_) ?_)
  · exact mul_le_mul_of_nonpos_left
      (Real.log_le_log ha (le_max_right ..)) (by norm_num)
  · exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr
      (max_le (by linarith) (by linarith))) hs
  · have hinv : (max p a)⁻¹ ≤ a⁻¹ := by
      simpa using one_div_le_one_div_of_le ha (le_max_right p a)
    have hsq : ‖A‖^2 ≤ ‖A‖ := by rw [sq]; exact mul_le_of_le_one_left (norm_nonneg A) hu
    exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_right hinv _) hs)
      (sub_le_sub_left hsq _) (sub_nonneg.mpr hu) (by positivity)

/-- Pointwise log likelihood comparison at the same retained link. -/
theorem log_ratio (hs : 0 ≤ s) (hp : 0 < p) {A C : ℍ}
    (hu : ‖A‖ ≤ 1) (hadd : ‖A+C‖ ≤ 1+p) (hsub : ‖A-C‖ ≤ 1-p) (v : SU2) :
    Real.log (rho s A v) - Real.log (rho s C v) ≤
      -(3/2) * Real.log p + s*(1+p⁻¹)*(1-‖A‖) := by
  simpa only [sub_self, mul_zero, add_zero] using log_ratio_aux hs hp
    (by linarith [norm_nonneg (A-C)]) (abs_of_pos hp).le hu hadd hsub v

theorem signed_parts
    (hw : ∀ i ∈ I, 0 ≤ w i) (h1 : ∑ i ∈ I, w i = 1)
    (hε : ∀ i ∈ I, |ε i| ≤ 1) (hm : ∑ i ∈ I, w i * ε i = p)
    (hP : ∀ i ∈ I, ‖P i‖ ≤ 1) :
    ‖∑ i ∈ I, w i • P i‖ ≤ 1 ∧
    ‖(∑ i ∈ I, w i • P i) + ∑ i ∈ I, (w i * ε i) • P i‖ ≤ 1+p ∧
    ‖(∑ i ∈ I, w i • P i) - ∑ i ∈ I, (w i * ε i) • P i‖ ≤ 1-p := by
  refine ⟨(convex_sum hw hP).trans h1.le, ?_, ?_⟩
  · rw [← sum_add_distrib]
    rw [← congrArg₂ (· + ·) h1 hm, ← sum_add_distrib]
    simp only [← add_smul]
    refine convex_sum (fun i hi => ?_) hP
    nlinarith only [mul_nonneg (hw i hi) (neg_le_iff_add_nonneg.mp (abs_le.mp (hε i hi)).1)]
  · rw [← sum_sub_distrib]
    rw [← congrArg₂ (· - ·) h1 hm, ← sum_sub_distrib]
    simp only [← sub_smul]
    exact convex_sum (fun i hi => sub_nonneg.mpr (mul_le_of_le_one_right
      (hw i hi) (abs_le.mp (hε i hi)).2)) hP

/-- Positive mean sign after compensating for the sign of the outgoing
link. The proof also allows arbitrary coefficients between -1 and 1. -/
theorem signed_average (hs : 0 ≤ s) (hp : 0 < p)
    (hw : ∀ i ∈ I, 0 ≤ w i) (h1 : ∑ i ∈ I, w i = 1)
    (hε : ∀ i ∈ I, |ε i| ≤ 1) (hm : ∑ i ∈ I, w i * ε i = p)
    (hP : ∀ i ∈ I, ‖P i‖ ≤ 1) (v : SU2) :
    Real.log (rho s (∑ i ∈ I, w i • P i) v) -
        Real.log (rho s (∑ i ∈ I, (w i * ε i) • P i) v) ≤
      -(3/2) * Real.log p + s*(1+p⁻¹)*(1-‖∑ i ∈ I, w i • P i‖) := by
  obtain ⟨hu, ha, hb⟩ := signed_parts hw h1 hε hm hP
  exact log_ratio hs hp hu ha hb v

/-- An arbitrary unit reference path bounds the variable price by
mean squared chord length, including at a vanishing center. -/
theorem alignment (h1 : ∑ i ∈ I, w i = 1)
    (hP : ∀ i ∈ I, ‖P i‖ = 1) (v : SU2) :
    1-‖∑ i ∈ I, w i • P i‖ ≤ ∑ i ∈ I, w i * (‖quaternion v - P i‖^2 / 2) := by
  have h := (abs_le.mp (abs_pairing_le v (∑ i ∈ I, w i • P i))).2
  rw [pairing, inner_sum] at h
  refine (sub_le_sub_left h _).trans ?_
  conv_lhs => lhs; rw [← h1]
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i hi => le_of_eq ?_
  rw [norm_sub_sq_real, norm_quaternion, hP i hi, real_inner_smul_right]
  ring

end Mettapedia.QuantumTheory.YangMills.SU2WilsonSignedPaths
