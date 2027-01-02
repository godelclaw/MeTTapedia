/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedNormalizerHessian
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedJets
import Mathlib.Analysis.Convex.Deriv

/-!
# Local likelihood costs for the normalized SU(2) kernel

The fractional likelihood moment is the quotient of three actual Haar
normalizers. For nonvanishing means the radial part has a quadratic cost
independent of width, while the angular part has a thermal quadratic cost.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped Quaternion InnerProductSpace BigOperators

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedKernelLikelihood
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open SU2WilsonBlockIntegration.Thermal
open SU2WilsonAveragedHessian SU2WilsonAveragedNormalizerHessian
open SU2WilsonAveragedNormalizer (radialRemainder)
open SU2WilsonAveragedClassical (Z_eq_radial)
open SU2WilsonAveragedJets (polar quaternion_polar)

/-- The order-p likelihood moment for the actual Haar kernel with denominator r. -/
def likelihoodMoment (s p : ℝ) (q r : ℍ) : ℝ :=
  ∫ v : SU2, (rho s q v / rho s r v) ^ p * rho s r v

theorem likelihoodMoment_eq (s p : ℝ) (q r : ℍ) :
    likelihoodMoment s p q r =
      Z s (p • q - (p - 1) • r) * (Z s r ^ (p - 1) / Z s q ^ p) := by
  have hf (v : SU2) : (rho s q v / rho s r v) ^ p * rho s r v =
      weight s (p • q - (p - 1) • r) v * (Z s r ^ (p - 1) / Z s q ^ p) := by
    have hq := rho_pos s q v
    have hr := rho_pos s r v
    have hqr := div_pos hq hr
    have hzq := Real.rpow_pos_of_pos (Z_pos s q) p
    have hzr := Real.rpow_pos_of_pos (Z_pos s r) (p - 1)
    have hw := weight_pos s (p • q - (p - 1) • r) v
    apply Real.log_injOn_pos
      (mem_Ioi.mpr (mul_pos (Real.rpow_pos_of_pos hqr p) hr))
      (mem_Ioi.mpr (mul_pos hw (div_pos hzr hzq)))
    rw [Real.log_mul (Real.rpow_pos_of_pos hqr p).ne' hr.ne', Real.log_rpow hqr,
      Real.log_div hq.ne' hr.ne', Real.log_mul hw.ne' (div_pos hzr hzq).ne',
      Real.log_div hzr.ne' hzq.ne', Real.log_rpow (Z_pos s r), Real.log_rpow (Z_pos s q)]
    have hlog (z : ℍ) : Real.log (rho s z v) = Real.log (weight s z v) - Real.log (Z s z) :=
      Real.log_div (weight_pos s z v).ne' (Z_pos s z).ne'
    rw [hlog q, hlog r]
    simp only [
      weight, ContinuousMap.coe_mk, Real.log_exp, pairing, inner_sub_right, real_inner_smul_right]
    ring
  simp_rw [likelihoodMoment, hf, integral_mul_const]
  rfl

theorem likelihoodMoment_pos (s p : ℝ) (q r : ℍ) :
    0 < likelihoodMoment s p q r := by
  rw [likelihoodMoment_eq]
  exact mul_pos (Z_pos _ _) (div_pos (Real.rpow_pos_of_pos (Z_pos _ _) _)
    (Real.rpow_pos_of_pos (Z_pos _ _) _))

theorem log_likelihoodMoment_eq (s p : ℝ) (q r : ℍ) :
    Real.log (likelihoodMoment s p q r) =
      Real.log (Z s (p • q - (p - 1) • r)) + (p - 1) * Real.log (Z s r) -
        p * Real.log (Z s q) := by
  have hq := Real.rpow_pos_of_pos (Z_pos s q) p
  have hr := Real.rpow_pos_of_pos (Z_pos s r) (p - 1)
  rw [likelihoodMoment_eq, Real.log_mul (Z_pos _ _).ne' (div_pos hr hq).ne',
    Real.log_div hr.ne' hq.ne', Real.log_rpow (Z_pos _ _), Real.log_rpow (Z_pos _ _)]
  ring

private lemma log_Z_le_add {s : ℝ} (hs : 0 ≤ s) (q r : ℍ) :
    Real.log (Z s q) ≤ Real.log (Z s r) + s * ‖q - r‖ := by
  have h : Z s q ≤ Real.exp (s * ‖q - r‖) * Z s r := by
    rw [Z, Z, ← integral_const_mul]
    apply integral_mono
      (CompactTransferGap.IntegralKernel.integrable_continuous_fun volume (weight s q).continuous)
      ((CompactTransferGap.IntegralKernel.integrable_continuous_fun volume (weight s r).continuous).const_mul _)
    intro v
    change Real.exp (s * pairing v q) ≤ Real.exp (s * ‖q - r‖) * Real.exp (s * pairing v r)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hd := (le_abs_self (pairing v (q - r))).trans (abs_pairing_le v (q - r))
    have he : pairing v (q - r) = pairing v q - pairing v r := by simp [pairing, inner_sub_right]
    rw [he] at hd
    nlinarith only [mul_le_mul_of_nonneg_left hd hs]
  have hl : Real.log (Z s q) ≤ Real.log (Real.exp (s * ‖q - r‖) * Z s r) :=
    Real.strictMonoOn_log.monotoneOn (Z_pos s q)
      (mul_pos (Real.exp_pos _) (Z_pos s r)) h
  rw [Real.log_mul (Real.exp_pos _).ne' (Z_pos s r).ne', Real.log_exp] at hl
  linarith only [hl]

/-- The pointwise log likelihood retains the full Haar normalizer at both
centers, including centers of zero length. -/
theorem abs_log_rho_sub_le {s : ℝ} (hs : 0 ≤ s) (q r : ℍ) (v : SU2) :
    |Real.log (rho s q v) - Real.log (rho s r v)| ≤ 2 * s * ‖q - r‖ := by
  have hZ : |Real.log (Z s q) - Real.log (Z s r)| ≤ s * ‖q - r‖ := by
    have h := log_Z_le_add hs q r
    have h' := log_Z_le_add hs r q
    rw [norm_sub_rev r q] at h'
    exact abs_le.mpr ⟨by linarith only [h'], by linarith only [h]⟩
  have hlog (z : ℍ) : Real.log (rho s z v) = s * pairing v z - Real.log (Z s z) := by
    rw [rho, Real.log_div (weight_pos s z v).ne' (Z_pos s z).ne']
    simp only [weight, ContinuousMap.coe_mk, Real.log_exp]
  rw [hlog, hlog, show s * pairing v q - Real.log (Z s q) -
      (s * pairing v r - Real.log (Z s r)) =
      s * pairing v (q - r) - (Real.log (Z s q) - Real.log (Z s r)) by
    unfold pairing
    rw [inner_sub_right]
    ring]
  calc
    _ ≤ |s * pairing v (q - r)| + |Real.log (Z s q) - Real.log (Z s r)| := abs_sub _ _
    _ ≤ s * ‖q - r‖ + s * ‖q - r‖ := by
      rw [abs_mul, abs_of_nonneg hs]
      exact add_le_add (mul_le_mul_of_nonneg_left (abs_pairing_le _ _) hs) hZ
    _ = _ := by ring

/-- A bound for all centers, including zero and opposite directions. -/
theorem log_likelihoodMoment_le_displacement {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    (q r : ℍ) : Real.log (likelihoodMoment s (1 + δ) q r) ≤ 2 * δ * s * ‖q - r‖ := by
  rw [log_likelihoodMoment_eq, show (1 + δ) - 1 = δ by ring]
  have h := log_Z_le_add hs ((1 + δ) • q - δ • r) q
  have h' := mul_le_mul_of_nonneg_left (log_Z_le_add hs r q) hδ
  have he : (1 + δ) • q - δ • r - q = δ • (q - r) := by module
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ] at h
  rw [norm_sub_rev r q] at h'
  linear_combination h + h'

private lemma log_radialZ_le_add (s : ℝ) {a b : ℝ} (hs : 0 ≤ s) (hab : a ≤ b) :
    Real.log (radialZ s b) ≤ Real.log (radialZ s a) + s * (b - a) := by
  simpa only [radialZ, ← sub_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hab), norm_one, mul_one] using log_Z_le_add hs (b • (1 : ℍ)) (a • (1 : ℍ))

private lemma radial_affine_bound {s δ r t : ℝ} (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    (ht : (1 / 4 : ℝ) ≤ t)
    (ha : (1 / 4 : ℝ) ≤ (1 + δ) * r - δ * t) :
    Real.log (radialZ s ((1 + δ) * r - δ * t)) + δ * Real.log (radialZ s t) -
        (1 + δ) * Real.log (radialZ s r) ≤ 832 * δ * (1 + δ) * (r - t)^2 := by
  let f : ℝ → ℝ := fun x => radialRemainder s x - 832 * x^2
  let f' : ℝ → ℝ := fun x => s * (radialMean s x - 1) - 1664 * x
  have hf' (x : ℝ) : HasDerivAt f (f' x) x := by
    have h : HasDerivAt (fun y : ℝ => 832 * y^2) (1664 * x) x := by
      convert! ((hasDerivAt_pow 2 x).const_mul (832 : ℝ)) using 1
      norm_num [← mul_assoc]
    exact (hasDerivAt_radialRemainder s x).sub h
  have hf'' (x : ℝ) : HasDerivAt f' (s^2 * radialVariance (s * x) - 1664) x := by
    have h := (((hasDerivAt_radialMean_variance s x).sub_const 1).const_mul s).sub
      ((hasDerivAt_id x).const_mul 1664)
    simpa [f', pow_two, mul_assoc] using! h
  have hconc : ConcaveOn ℝ (Ici (1 / 4 : ℝ)) f := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici _)
      (fun x _ => (hf' x).continuousAt.continuousWithinAt)
      (fun x _ => (hf' x).hasDerivWithinAt)
      (fun x _ => (hf'' x).hasDerivWithinAt)
    intro x hx
    have hx' : (1 / 4 : ℝ) < x := by simpa only [interior_Ici, mem_Ioi] using hx
    have h := scaled_radialVariance_le (mul_nonneg hs (by linarith only [hx']))
    have hz := radialVariance_nonneg (s * x)
    have h1 : (1 / 4 : ℝ)^2 ≤ x^2 := by nlinarith only [hx', sq_nonneg (x - 1/4)]
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (sq_nonneg s) hz)
    linear_combination 16 * h + 16 * h2
  let p := 1 + δ
  let a := p * r - δ * t
  have hp : 0 < p := by dsimp [p]; positivity
  have hw : (1 / p : ℝ) + δ / p = 1 := by dsimp [p]; field_simp
  have hx : (1 / p : ℝ) • a + (δ / p : ℝ) • t = r := by
    simp only [smul_eq_mul]
    dsimp [a, p]
    field_simp
    ring
  have h := hconc.2 (x := a) (y := t) ha ht
    (div_nonneg zero_le_one hp.le) (div_nonneg hδ hp.le) hw
  rw [hx] at h
  simp only [smul_eq_mul] at h
  have hh : f a + δ * f t ≤ p * f r := by
    have h' := mul_le_mul_of_nonneg_left h hp.le
    have he (z w : ℝ) : p * (z / p * w) = z * w := by field_simp
    rw [mul_add, he, he, one_mul] at h'
    exact h'
  dsimp [f, a, p, radialRemainder] at hh
  change Real.log (radialZ s ((1+δ)*r-δ*t)) + δ * Real.log (radialZ s t) -
    (1+δ) * Real.log (radialZ s r) ≤ _
  nlinarith only [hh]

private lemma extrapolated_norm_bound {δ r t : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (hr : (1 / 2 : ℝ) ≤ r) (ht : (1 / 2 : ℝ) ≤ t) (ht' : t ≤ 1)
    (u v : SU2) :
    let a := (1 + δ) * r - δ * t
    a ≤ ‖((1 + δ) * r) • quaternion u - (δ * t) • quaternion v‖ ∧
      ‖((1 + δ) * r) • quaternion u - (δ * t) • quaternion v‖ ≤
        a + (1 + δ) * δ * ‖quaternion u - quaternion v‖^2 := by
  dsimp only
  let a := (1 + δ) * r - δ * t
  let z := ((1 + δ) * r) • quaternion u - (δ * t) • quaternion v
  let d := ‖quaternion u - quaternion v‖^2
  have ha : r / 2 ≤ a := by
    dsimp [a]
    nlinarith only [mul_nonneg hδ (sub_nonneg.mpr (show t ≤ 2*r by linarith only [hr, ht'])),
      mul_nonneg (sub_nonneg.mpr hδ') (by linarith only [hr] : 0 ≤ r)]
  have hd : 0 ≤ (1 + δ) * δ * d := by dsimp [d]; positivity
  have hs : ‖z‖^2 = a^2 + ((1 + δ) * δ * d) * (r * t) := by
    simp only [z, d, a, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, norm_quaternion,
      mul_one, sq_abs, real_inner_smul_left, real_inner_smul_right, one_pow]
    ring
  constructor
  · have hh := mul_nonneg hd (mul_nonneg (by linarith only [hr]) (by linarith only [ht]))
    change a ≤ ‖z‖
    nlinarith only [hs, hh, norm_nonneg z, ha, hr]
  · have hh : r*t ≤ 2*a := by
      nlinarith only [ha, mul_nonneg (sub_nonneg.mpr ht') (by linarith only [hr] : 0 ≤ r)]
    have hl := mul_le_mul_of_nonneg_left hh hd
    change ‖z‖ ≤ a + (1+δ)*δ*d
    nlinarith only [hs, hl, norm_nonneg z, ha, hr, hd, sq_nonneg ((1+δ)*δ*d)]

/-- The fractional moment separates a width-independent radial cost from a
quadratic angular cost. The extrapolated center stays away from zero. -/
theorem log_likelihoodMoment_le {s δ r t : ℝ} (hs : 0 ≤ s)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (hr : (1 / 2 : ℝ) ≤ r) (ht : (1 / 2 : ℝ) ≤ t) (ht' : t ≤ 1)
    (u v : SU2) :
    Real.log (likelihoodMoment s (1+δ) (r • quaternion u) (t • quaternion v)) ≤
      (1+δ)*δ*(832*(r-t)^2 + s*‖quaternion u-quaternion v‖^2) := by
  let a := (1 + δ) * r - δ * t
  let z := ((1 + δ) * r) • quaternion u - (δ * t) • quaternion v
  have hb : (1 / 4 : ℝ) ≤ a := by
    dsimp [a]
    nlinarith only [mul_nonneg hδ (sub_nonneg.mpr (show t ≤ 2*r by linarith only [hr, ht'])),
      mul_nonneg (sub_nonneg.mpr hδ') (by linarith only [hr] : 0 ≤ r), hr]
  have hrad := radial_affine_bound hs hδ (by linarith only [ht]) hb
  have hx := extrapolated_norm_bound hδ hδ' hr ht ht' u v
  change a ≤ ‖z‖ ∧ ‖z‖ ≤ a + (1+δ)*δ*‖quaternion u-quaternion v‖^2 at hx
  have hy := log_radialZ_le_add s hs hx.1
  have hw := mul_le_mul_of_nonneg_left hx.2 hs
  rw [log_likelihoodMoment_eq]
  have hq : ‖r • quaternion u‖ = r := by simp [norm_smul, abs_of_nonneg (by linarith only [hr] : 0≤r)]
  have hp : ‖t • quaternion v‖ = t := by simp [norm_smul, abs_of_nonneg (by linarith only [ht] : 0≤t)]
  rw [show (1+δ)-1 = δ by ring]
  simp only [smul_smul]
  change Real.log (Z s z) + δ * Real.log (Z s (t • quaternion v)) -
    (1+δ) * Real.log (Z s (r • quaternion u)) ≤ _
  rw [Z_eq_radial s z, Z_eq_radial s (t • quaternion v), Z_eq_radial s (r • quaternion u), hq, hp]
  change Real.log (radialZ s ‖z‖) + δ * Real.log (radialZ s t) -
    (1+δ) * Real.log (radialZ s r) ≤ _
  change Real.log (radialZ s a) + δ * Real.log (radialZ s t) -
    (1+δ) * Real.log (radialZ s r) ≤ _ at hrad
  linear_combination hrad + hy + hw

private lemma norm_smul_polar {q : ℍ} (hq : q ≠ 0) : ‖q‖ • quaternion (polar q) = q := by
  rw [quaternion_polar hq, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hq), one_smul]

/-- Two arbitrary centers can be compared through any shared unit reference.
This estimate charges only their squared displacements from that reference. -/
theorem log_likelihoodMoment_le_common_reference {s δ : ℝ} (hs : 1 ≤ s)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2)
    (q r : ℍ) (hq : ‖q‖ ≤ 1) (hr : ‖r‖ ≤ 1) (v : SU2) :
    Real.log (likelihoodMoment s (1 + δ) q r) ≤
      2508 * δ * s * (‖q - quaternion v‖^2 + ‖r - quaternion v‖^2) := by
  have hs0 : 0 ≤ s := by linarith only [hs]
  let D := ‖q - quaternion v‖^2 + ‖r - quaternion v‖^2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hqr : ‖q - r‖^2 ≤ 2 * D := by
    have ht : ‖q - r‖ ≤ ‖q - quaternion v‖ + ‖r - quaternion v‖ := by
      simpa only [dist_eq_norm, norm_sub_rev (quaternion v) r] using dist_triangle q (quaternion v) r
    have hh := pow_le_pow_left₀ (norm_nonneg _) ht 2
    dsimp [D]
    nlinarith only [hh, sq_nonneg (‖q-quaternion v‖ - ‖r-quaternion v‖)]
  by_cases hh : (1 / 2 : ℝ) ≤ ‖q‖ ∧ (1 / 2 : ℝ) ≤ ‖r‖
  · have hq0 : q ≠ 0 := norm_ne_zero_iff.mp (by linarith only [hh.1])
    have hr0 : r ≠ 0 := norm_ne_zero_iff.mp (by linarith only [hh.2])
    have h := log_likelihoodMoment_le hs0 hδ hδ' hh.1 hh.2 hr (polar q) (polar r)
    rw [norm_smul_polar hq0, norm_smul_polar hr0] at h
    have hd := sq_nonneg ‖quaternion (polar q) - quaternion (polar r)‖
    have he : ‖q - r‖^2 = (‖q‖ - ‖r‖)^2 +
        ‖q‖ * ‖r‖ * ‖quaternion (polar q) - quaternion (polar r)‖^2 := by
      conv_lhs => rw [← norm_smul_polar hq0, ← norm_smul_polar hr0]
      simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, norm_quaternion,
        mul_one, sq_abs, real_inner_smul_left, real_inner_smul_right, one_pow]
      ring
    have hrad : (‖q‖ - ‖r‖)^2 ≤ ‖q - r‖^2 := by
      nlinarith only [he, mul_nonneg (mul_nonneg (norm_nonneg q) (norm_nonneg r)) hd]
    have hangle : ‖quaternion (polar q) - quaternion (polar r)‖^2 ≤ 4 * ‖q - r‖^2 := by
      have hb := mul_le_mul hh.1 hh.2 (by norm_num : (0 : ℝ) ≤ 1/2) (norm_nonneg _)
      have hc := mul_le_mul_of_nonneg_right hb hd
      nlinarith only [he, hc, sq_nonneg (‖q‖ - ‖r‖)]
    have hδp : 0 ≤ (1 + δ) * δ := by positivity
    calc
      _ ≤ (1 + δ) * δ * (832 * (‖q‖ - ‖r‖)^2 +
          s * ‖quaternion (polar q) - quaternion (polar r)‖^2) := h
      _ ≤ (1 + δ) * δ * ((832 + 4 * s) * ‖q - r‖^2) := by
        apply mul_le_mul_of_nonneg_left _ hδp
        linarith only [mul_le_mul_of_nonneg_left hrad (by norm_num : (0:ℝ) ≤ 832),
          mul_le_mul_of_nonneg_left hangle hs0]
      _ ≤ (3 / 2) * δ * ((836 * s) * (2 * D)) := by
        have h1 : (1 + δ) * δ ≤ (3 / 2) * δ := mul_le_mul_of_nonneg_right (by linarith only [hδ']) hδ
        have h2 : (832 + 4 * s) * ‖q - r‖^2 ≤ (836 * s) * (2 * D) :=
          mul_le_mul (by linarith only [hs]) hqr (sq_nonneg _) (by positivity)
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 2508 * δ * s * D := by ring
  · have ht : (1 / 4 : ℝ) ≤ D := by
      have hb (z : ℍ) (hz : ‖z‖ < 1 / 2) : (1 / 4 : ℝ) ≤ ‖z - quaternion v‖^2 := by
        have he : 1 ≤ ‖z - quaternion v‖ + ‖z‖ := by
          simpa only [sub_add_cancel, norm_quaternion, norm_sub_rev (quaternion v) z] using
            norm_add_le (quaternion v - z) z
        nlinarith only [he, hz, sq_nonneg (‖z-quaternion v‖ - 1/2)]
      push Not at hh
      by_cases h : ‖q‖ < 1/2
      · exact (hb q h).trans (le_add_of_nonneg_right (sq_nonneg _))
      · exact (hb r (hh (le_of_not_gt h))).trans (le_add_of_nonneg_left (sq_nonneg _))
    have h2 : ‖q - r‖ ≤ 2 := (norm_sub_le q r).trans (by linarith only [hq, hr])
    have h := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * δ * s)
    have h' := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 16 * δ * s)
    have h'' := mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg hδ hs0] :
      16*δ*s ≤ 2508*δ*s) hD
    exact (log_likelihoodMoment_le_displacement hs0 hδ q r).trans (by linarith only [h, h', h''])

/-- Likelihood moments of the independent retained-link kernels multiply
over the observed links. The index type can be any finite read set. -/
theorem integral_prod_likelihoodMoment {ι : Type*} [Fintype ι] (s p : ℝ) (q r : ι → ℍ) :
    (∫ V : ι → SU2, ∏ i, ((rho s (q i) (V i) / rho s (r i) (V i)) ^ p * rho s (r i) (V i))) =
      ∏ i, likelihoodMoment s p (q i) (r i) := by
  exact integral_fintype_prod_volume_eq_prod
    (fun i (v : SU2) => (rho s (q i) v / rho s (r i) v) ^ p * rho s (r i) v)

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedKernelLikelihood
