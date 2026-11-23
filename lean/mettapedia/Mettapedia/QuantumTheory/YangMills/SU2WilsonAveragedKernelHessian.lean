/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedKernelStack
import Mettapedia.QuantumTheory.YangMills.WilsonKernelRadialKinetic

/-!
# Lower Hessian bounds for normalized Wilson kernels

Along actual link motions the leading term is the squared difference
of the output and mean velocities. A local alignment deficit controls
the lower error even at a zero mean, where the full log normalizer
still has a positive semidefinite ambient Hessian.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Finset MeasureTheory
open scoped Classical Quaternion InnerProductSpace ContDiff Topology

namespace Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedKernelHessian

open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open SU2WilsonAveragedClassical SU2WilsonAveragedHessian
open SU2WilsonAveragedNormalizer (radialMean_scale)
open SU2WilsonAveragedNormalizerHessian
open SU2WilsonAveragedStein (contDiff_Z)
open SU2WilsonAveragedThermalResponse (radialMean_nonneg)
open WilsonKernelGlobalJets (logZ_hessian norm_logZ_fderiv pairingMark relativeKernelCost_log)
open WilsonBlockElimination (covariance_self_nonneg)
open WilsonKernelRadialKinetic (mean_logZ_kinetic_lower velocityEnergy_eq)

private lemma logZ_curve_second_lower {s : ℝ} (hs : 0 ≤ s) {m : ℝ → ℍ}
    (hm : ContDiff ℝ 2 m) :
    -s*‖deriv (deriv m) 0‖ ≤ deriv (deriv (fun t => Real.log (Z s (m t)))) 0 := by
  let L := fun a : ℍ => Real.log (Z s a)
  have hL : ContDiff ℝ ω L := (contDiff_Z s).log (fun a => (Z_pos s a).ne')
  have hd := (hL.fderiv_right (m := ω) (by simp)).differentiable (by simp)
  have hm' (t : ℝ) : HasDerivAt m (deriv m t) t :=
    (hm.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have he : deriv (fun t => L (m t)) = fun t => fderiv ℝ L (m t) (deriv m t) :=
    funext (fun t =>
      (((hL.differentiable (by simp) (m t)).hasFDerivAt).comp_hasDerivAt t (hm' t)).deriv)
  change _ ≤ deriv (deriv (fun t => L (m t))) 0
  have hx := (((hd (m 0)).hasFDerivAt.comp_hasDerivAt 0 (hm' 0)).clm_apply
    hm.differentiable_deriv_two.differentiableAt.hasDerivAt).deriv
  rw [he]
  simp only [Function.comp_def] at hx
  rw [hx]
  have hpos : 0 ≤ fderiv ℝ (fderiv ℝ L) (m 0) (deriv m 0) (deriv m 0) := by
    dsimp only [L]
    rw [logZ_hessian]
    exact mul_nonneg (sq_nonneg s) (covariance_self_nonneg volume
      (weight s (m 0)) (pairingMark (deriv m 0)) (weight_pos s (m 0)))
  have hnorm := ContinuousLinearMap.le_opNorm (fderiv ℝ L (m 0)) (deriv (deriv m) 0)
  have hfirst : ‖fderiv ℝ L (m 0)‖ ≤ s := by
    simpa only [abs_of_nonneg hs] using norm_logZ_fderiv s (m 0)
  have hacc := hnorm.trans (mul_le_mul_of_nonneg_right hfirst (norm_nonneg _))
  rw [Real.norm_eq_abs] at hacc
  linarith only [hpos, (abs_le.mp hacc).1]

private lemma unit_curve_inner_accel {v : ℝ → ℍ} (hv : ContDiff ℝ 2 v)
    (hunit : ∀ t, ‖v t‖ = 1) : ⟪deriv (deriv v) 0, v 0⟫_ℝ = -‖deriv v 0‖^2 := by
  have he : (fun t => ⟪v t, v t⟫_ℝ) = fun _ : ℝ => (1 : ℝ) := by
    funext t
    simp only [real_inner_self_eq_norm_sq, hunit, one_pow]
  have h := hasDerivAt_deriv_inner hv hv
  rw [he, deriv_const'] at h
  have hz := h.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  rw [real_inner_comm (deriv (deriv v) 0) (v 0), real_inner_self_eq_norm_sq] at hz
  linarith only [hz]

private lemma row_smooth {v : ℝ → SU2} {m : ℝ → ℍ}
    (hv : ContDiff ℝ 2 (fun t => quaternion (v t))) (hm : ContDiff ℝ 2 m) (s : ℝ) :
    ContDiff ℝ 2 (fun t => relativeKernelCost s (m t) (v t)) := by
  simp_rw [relativeKernelCost_log, pairing]
  have hz : ContDiff ℝ 2 (fun a : ℍ => Real.log (Z s a)) :=
    ((contDiff_Z s).of_le (by simp : (2 : WithTop ℕ∞) ≤ ω)).log (fun a => (Z_pos s a).ne')
  exact ((contDiff_const.mul (hv.inner ℝ hm)).add (hz.comp hm)).add contDiff_const

private lemma radial_gradient_contact {s : ℝ} (hs : 0 ≤ s) (q m : ℍ)
    (hq : ‖q‖ = 1) (hr : (1/2 : ℝ) ≤ ‖m‖) (hr₁ : ‖m‖ ≤ 1) :
    let r := ‖m‖
    let c := radialMean s r
    let d := 1 - ⟪q,m⟫_ℝ
    ‖(s*c/r) • m - s • q‖ ≤ 16 + s*d + 2*s*Real.sqrt d := by
  let r := ‖m‖
  let c := radialMean s r
  let d := 1 - ⟪q,m⟫_ℝ
  have hp : ⟪q,m⟫_ℝ ≤ r := by
    simpa only [hq, one_mul] using (le_abs_self _).trans (abs_real_inner_le_norm q m)
  have hr₁' : r ≤ 1 := hr₁
  have hd : 0 ≤ d := by dsimp only [d]; linarith only [hp, hr₁']
  have hdef : 1-r ≤ d := by dsimp only [d]; linarith
  have hqM : ‖q-m‖ ≤ 2*Real.sqrt d := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*Real.sqrt d)).mp
    rw [norm_sub_sq_real, hq]
    change 1^2-2*⟪q,m⟫_ℝ+‖m‖^2 ≤ (2*Real.sqrt d)^2
    have he : 1-⟪q,m⟫_ℝ = d := rfl
    nlinarith only [he, hd, Real.sq_sqrt hd, pow_le_pow_left₀ (norm_nonneg m) hr₁ 2]
  have hr₀ : 0 < r := by change 1/2 ≤ r at hr; linarith only [hr]
  have hc : s*(1-c) ≤ 16 := by
    have h := normalizer_coefficient_le (mul_nonneg hs hr₀.le)
    rw [← radialMean_scale s r] at h
    have h' : s*(1-c) ≤ 8/r := (le_div_iff₀ hr₀).mpr (by dsimp only [c]; nlinarith only [h])
    exact h'.trans ((div_le_iff₀ hr₀).mpr (by linarith only [hr]))
  have hcr : |s*c-s*r| ≤ 16+s*d := by
    have h₁ : 0 ≤ s*(1-c) := mul_nonneg hs (sub_nonneg.mpr (radialMean_le_one s r))
    have h₂ := mul_le_mul_of_nonneg_left hdef hs
    have h₃ := mul_nonneg hs (sub_nonneg.mpr hr₁')
    exact abs_le.mpr ⟨by linarith only [hc, h₂, h₃], by linarith only [h₁, h₂]⟩
  let u := r⁻¹ • m
  have hu : ‖u‖ = 1 := by
    rw [show ‖u‖ = ‖r⁻¹ • m‖ by rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr₀)]
    exact inv_mul_cancel₀ hr₀.ne'
  have hsplit : (s*c/r) • m-s • q = (s*c-s*r) • u + s • (m-q) := by
    have he : (s*c-s*r)*r⁻¹+s = s*c/r := by field_simp [hr₀.ne']; ring
    calc
      _ = ((s*c-s*r)*r⁻¹+s) • m-s • q := by rw [he]
      _ = _ := by simp only [u, add_smul, smul_smul, smul_sub]; abel
  change ‖(s*c/r) • m - s • q‖ ≤ _
  rw [hsplit]
  calc
    _ ≤ ‖(s*c-s*r) • u‖ + ‖s • (m-q)‖ := norm_add_le _ _
    _ = |s*c-s*r| + s*‖q-m‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, hu, mul_one, norm_sub_rev m q]
    _ ≤ _ := by linarith only [hcr, mul_le_mul_of_nonneg_left hqM hs]

private lemma norm_chord_le_sqrt_defect (q m : ℍ) (hq : ‖q‖ = 1) (hm : ‖m‖ ≤ 1) :
    ‖q-m‖ ≤ 2*Real.sqrt (1-⟪q,m⟫_ℝ) := by
  have h : ⟪q,m⟫_ℝ ≤ ‖m‖ := by
    simpa only [hq, one_mul] using (le_abs_self _).trans (abs_real_inner_le_norm q m)
  have hd : 0 ≤ 1-⟪q,m⟫_ℝ := by linarith only [h, hm]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*Real.sqrt (1-⟪q,m⟫_ℝ))).mp
  rw [norm_sub_sq_real, hq]
  nlinarith only [hd, Real.sq_sqrt hd, pow_le_pow_left₀ (norm_nonneg m) hm 2]

/-- The true one-row logarithmic cost, along motions of both layers.
Its lower error uses a local scalar defect and a deterministic path
speed budget. Positivity of the ambient log normalizer handles zero means. -/
theorem row_second_lower {s : ℝ} (hs : 0 ≤ s)
    (P : PathIndex → ℝ → ℍ) (a : PathIndex → ℝ)
    (hP : ∀ i, UnitCurveJet (P i) 0 (a i)) (v : ℝ → SU2) (b : ℝ)
    (hv : UnitCurveJet (fun t => quaternion (v t)) 0 b) :
    let q := fun t => quaternion (v t)
    let m := meanCurve P
    let d := 1 - ⟪q 0, m 0⟫_ℝ
    let J := (1/16 : ℝ) * ∑ i, a i ^ 2
    s*‖deriv q 0 - deriv m 0‖^2 - 2*s*Real.sqrt d*b^2 -
      (32 + 17*s*d + 2*s*Real.sqrt d)*J ≤
        deriv (deriv (fun t => relativeKernelCost s (m t) (v t))) 0 := by
  let q := fun t => quaternion (v t)
  let m := meanCurve P
  let d := 1 - ⟪q 0, m 0⟫_ℝ
  let J := (1/16 : ℝ) * ∑ i, a i ^ 2
  let r := ‖m 0‖
  let c := radialMean s r
  let lam := s*c/r
  have hm : ContDiff ℝ 2 m := contDiff_meanCurve P (fun i => (hP i).smooth)
  have hr₁ : r ≤ 1 := by
    change ‖(1/16 : ℝ) • ∑ i, P i 0‖ ≤ 1
    rw [norm_smul]
    norm_num only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1/16)]
    have h := norm_sum_le (univ : Finset PathIndex) (fun i => P i 0)
    simp only [fun i => (hP i).unit 0, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by norm_num [PathIndex,
      MaxwellAveragedBlock.Cell])
  have hu : ‖q 0‖ = 1 := hv.unit 0
  have hp : ⟪q 0, m 0⟫_ℝ ≤ r := by
    simpa only [hu, one_mul] using (le_abs_self _).trans (abs_real_inner_le_norm (q 0) (m 0))
  have hd : 0 ≤ d := by dsimp only [d]; linarith only [hp, hr₁]
  have hrd : 1-r ≤ d := by dsimp only [d]; linarith only [hp]
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hmb : ‖deriv m 0‖^2 ≤ J ∧ ‖deriv (deriv m) 0‖ ≤ J :=
    meanCurve_jet_bounds P a 0 hP
  have he : (fun t => relativeKernelCost s (m t) (v t)) =
      fun t => (-s) * ⟪q t,m t⟫_ℝ + Real.log (Z s (m t)) + Real.log (rho s 1 1) :=
    funext (fun t => relativeKernelCost_log s (m t) (v t))
  have hL : ContDiff ℝ 2 (fun t => Real.log (Z s (m t))) :=
    (((contDiff_Z s).of_le (by simp : (2 : WithTop ℕ∞) ≤ ω)).log
      (fun u => (Z_pos s u).ne')).comp hm
  dsimp only
  rw [he, deriv_add_const', deriv_deriv_add_of_contDiffAt
    (contDiffAt_const.mul ((hv.smooth.inner ℝ hm).contDiffAt)) hL.contDiffAt,
    SU2WilsonAveragedSmallFieldHessian.deriv2_const_mul,
    (hasDerivAt_deriv_inner hv.smooth hm).deriv]
  change _ ≤ (-s)*(⟪q 0,deriv (deriv m) 0⟫_ℝ + 2*⟪deriv q 0,deriv m 0⟫_ℝ +
    ⟪deriv (deriv q) 0,m 0⟫_ℝ) + deriv (deriv (fun t => Real.log (Z s (m t)))) 0
  have hcontact : ⟪deriv (deriv q) 0,m 0⟫_ℝ ≤ -‖deriv q 0‖^2 + 2*Real.sqrt d*b^2 := by
    have h := (le_abs_self _).trans (abs_real_inner_le_norm (deriv (deriv q) 0) (m 0-q 0))
    have hm_q : ‖m 0-q 0‖ ≤ 2*Real.sqrt d := by
      simpa only [norm_sub_rev (q 0) (m 0)] using norm_chord_le_sqrt_defect (q 0) (m 0) hu hr₁
    have h' := h.trans (mul_le_mul (show ‖deriv (deriv q) 0‖ ≤ b^2 from hv.acceleration)
      hm_q (norm_nonneg _) (sq_nonneg b))
    rw [inner_sub_right, unit_curve_inner_accel (v := q) hv.smooth hv.unit] at h'
    linarith only [h']
  have hnorm : ‖deriv q 0-deriv m 0‖^2 =
      ‖deriv q 0‖^2-2*⟪deriv q 0,deriv m 0⟫_ℝ+‖deriv m 0‖^2 := norm_sub_sq_real _ _
  change s*‖deriv q 0-deriv m 0‖^2-2*s*Real.sqrt d*b^2-
    (32+17*s*d+2*s*Real.sqrt d)*J ≤ _
  rw [hnorm]
  have hcon := mul_le_mul_of_nonneg_left hcontact hs
  by_cases hann : (1/2 : ℝ) ≤ r
  · have hr : 0 < r := by linarith only [hann]
    have hc := normalizer_coefficient_le (mul_nonneg hs hr.le)
    rw [← radialMean_scale s r] at hc
    have hsc : s*(1-c) ≤ 16 :=
      ((le_div_iff₀ hr).mpr (by dsimp only [c]; nlinarith only [hc]) : s*(1-c) ≤ 8/r).trans
        ((div_le_iff₀ hr).mpr (by linarith only [hann]))
    have hlam : s-16 ≤ lam := by
      apply (le_div_iff₀ hr).mpr
      have hc₀ : 0 ≤ c := radialMean_nonneg hs hr.le
      have hcr := mul_le_mul_of_nonneg_left hr₁ (mul_nonneg hs hc₀)
      have hle : s-16 ≤ s*c := by linarith only [hsc]
      exact (mul_le_mul_of_nonneg_right hle hr.le).trans (by simpa only [mul_one] using hcr)
    have hk := mean_logZ_kinetic_lower hs P (fun i => (hP i).smooth)
      (fun i t => (hP i).unit t) 0 hann
    change lam*(‖deriv m 0‖^2+⟪m 0,deriv (deriv m) 0⟫_ℝ) -
      8*s*(1-r^2)*_ ≤ deriv (deriv (fun t => Real.log (Z s (m t)))) 0 at hk
    have hE : WilsonKernelRadialKinetic.velocityEnergy (fun i => deriv (P i) 0) ≤ J := by
      rw [velocityEnergy_eq]
      apply (sub_le_self _ (sq_nonneg _)).trans
      exact mul_le_mul_of_nonneg_left (sum_le_sum (fun i (_ : i ∈ (univ : Finset PathIndex)) =>
        pow_le_pow_left₀ (norm_nonneg _) (hP i).speed 2)) (by norm_num)
    have hdisp : 1-r^2 ≤ 2*d := by nlinarith only [hrd, sq_nonneg (1-r)]
    have hrad := mul_le_mul_of_nonneg_left (mul_le_mul hdisp hE
      (WilsonKernelRadialKinetic.velocityEnergy_nonneg _)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hd)) (by positivity : 0 ≤ 8*s)
    have hac := (abs_real_inner_le_norm (lam • m 0-s • q 0) (deriv (deriv m) 0)).trans
      (mul_le_mul (radial_gradient_contact hs (q 0) (m 0) (hv.unit 0) hann hr₁)
        hmb.2 (norm_nonneg _) (by positivity : 0 ≤ 16 + s*d + 2*s*Real.sqrt d))
    have hacc := (neg_le_neg hac).trans (neg_abs_le _)
    change -((16+s*d+2*s*Real.sqrt d)*J) ≤
      ⟪lam • m 0-s • q 0,deriv (deriv m) 0⟫_ℝ at hacc
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left] at hacc
    nlinarith only [hk, hcon, hrad, hacc,
      mul_le_mul_of_nonneg_right hlam (sq_nonneg ‖deriv m 0‖),
      mul_le_mul_of_nonneg_left hmb.1 (by norm_num : (0 : ℝ) ≤ 16)]
  · have hd' : (1/2 : ℝ) ≤ d := by linarith only [hrd, lt_of_not_ge hann]
    have hz := logZ_curve_second_lower hs hm
    have hi : ⟪q 0, deriv (deriv m) 0⟫_ℝ ≤ J := by
      exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
        (by rw [hu, one_mul]; exact hmb.2)
    have hJ' : s*J ≤ 2*s*d*J := by
      nlinarith only [mul_nonneg (mul_nonneg hs hJ) (sub_nonneg.mpr hd')]
    have hbudget : 3*s*J ≤ (32+17*s*d+2*s*Real.sqrt d)*J := by
      nlinarith only [hJ, hJ', mul_nonneg hs hJ,
        mul_nonneg (mul_nonneg hs (Real.sqrt_nonneg d)) hJ]
    nlinarith only [hz, hcon, mul_le_mul_of_nonneg_left hi hs, hbudget,
      mul_le_mul_of_nonneg_left hmb.1 hs, mul_le_mul_of_nonneg_left hmb.2 hs,
      hJ', mul_nonneg (mul_nonneg hs (Real.sqrt_nonneg d)) hJ]

open StrongCouplingCrossing (Link step)
open WilsonDyadicGeometry (doubleIndex scaleIndex)
open MaxwellAveragedBlock (cellPoint)
open WilsonBlockGauge (gaugeFix IsTree coordinateGauge_eq_one)
open SU2WilsonAveragedBlock (Field)
open SU2WilsonAveragedPaths (mean path norm_mean_le)
open SU2WilsonAveragedRooted (sum_cells_pair)
open WilsonHaarSchurResponse (coarseRay)
open WilsonFlatKineticComparison (leftVariation)
open SU2WilsonAveragedSmallFieldHessian (deriv2_sum)

/-- Squared-speed budget of the two ordered legs, averaged over all paths. -/
def rowSpeedMass {n : ℕ} (a : Link 4 (doubleIndex n) → ℝ) (l : Link 4 n) : ℝ :=
  (1/16 : ℝ) * ∑ i : PathIndex, (a (cellPoint l.1 i,l.2) +
    a (cellPoint l.1 i+step l.2,l.2))^2

theorem sum_rowSpeedMass_le {n : ℕ} (a : Link 4 (doubleIndex n) → ℝ) :
    (∑ l, rowSpeedMass a l) ≤ (1/4 : ℝ) * ∑ e, (a e)^2 := by
  unfold rowSpeedMass
  rw [← mul_sum]
  have h := sum_le_sum (s := (univ : Finset (Link 4 n))) (fun l _ =>
    sum_le_sum (s := (univ : Finset PathIndex)) (fun i _ => show
      (a (cellPoint l.1 i,l.2)+a (cellPoint l.1 i+step l.2,l.2))^2 ≤
        2*((a (cellPoint l.1 i,l.2))^2+
          (a (cellPoint l.1 i+step l.2,l.2))^2) by
        linarith [sq_nonneg (a (cellPoint l.1 i,l.2)-
          a (cellPoint l.1 i+step l.2,l.2))]))
  simp only [← mul_sum] at h
  rw [sum_cells_pair n (fun e => (a e)^2)] at h
  linarith only [h]

private lemma coarseRay_eq_linkGeodesic (n : ℕ) (U : Field n)
    (A : Link 4 n → Vector) (t : ℝ) (l : Link 4 n) :
    coarseRay n U A t l = linkGeodesic (U l) (A l) t := by
  simp only [coarseRay, leftVariation, vectorL_imaginary, linkGeodesic]

private lemma coarseRay_speed (n : ℕ) (U : Field n)
    (A : Link 4 n → Vector) (l : Link 4 n) :
    ‖deriv (fun t => quaternion (coarseRay n U A t l)) 0‖ = ‖A l‖ := by
  simp_rw [coarseRay_eq_linkGeodesic, linkGeodesic, quaternion_mul]
  rw [((hasDerivAt_expChart (A l)).mul_const (quaternion (U l))).deriv, norm_mul,
    norm_imaginary, norm_quaternion, mul_one]

private lemma coarseRay_rooted (n : ℕ) (U : Field (doubleIndex n))
    (A : Link 4 (doubleIndex n) → Vector)
    (hU : ∀ e, IsTree e → U e = 1) (hA : ∀ e, IsTree e → A e = 0) (t : ℝ) :
    gaugeFix (coarseRay (doubleIndex n) U A t) = coarseRay (doubleIndex n) U A t := by
  have hg := coordinateGauge_eq_one (coarseRay _ U A t) (fun e he => by
    rw [coarseRay_eq_linkGeodesic, hU e he, hA e he]
    simp only [linkGeodesic, smul_zero, expChart_zero, one_mul])
  rw [gaugeFix, hg]
  funext e
  simp only [WilsonDyadicGeometry.gaugeAct, Pi.one_apply, one_mul, inv_one, mul_one]

/-- The local defect is the mean of the sixteen output-to-path potentials. -/
def rowAlignmentDefect {n : ℕ} (V : Field n) (U : Field (doubleIndex n))
    (l : Link 4 n) : ℝ := 1 - pairing (V l) (mean U l)

private lemma rowAlignmentDefect_nonneg {n : ℕ} (V : Field n) (U : Field (doubleIndex n))
    (l : Link 4 n) : 0 ≤ rowAlignmentDefect V U l := by
  unfold rowAlignmentDefect
  exact sub_nonneg.mpr (((abs_le.mp (abs_pairing_le _ _)).2).trans
    (SU2WilsonAveragedPaths.norm_mean_le U l))

/-- The actual rooted two-leg row. Every tree velocity is zero, including
the connectors, and the result permits motions of both adjacent fields. -/
theorem rooted_row_second_lower {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (V : Field n) (U : Field (doubleIndex n))
    (A : Link 4 n → Vector) (B : Link 4 (doubleIndex n) → Vector)
    (hU : ∀ e, IsTree e → U e = 1) (hB : ∀ e, IsTree e → B e = 0)
    (l : Link 4 n) :
    let d := rowAlignmentDefect V U l
    let J := rowSpeedMass (fun e => ‖B e‖) l
    (s/2-2*s*Real.sqrt d)*‖A l‖^2 -
      (s+32+17*s*d+2*s*Real.sqrt d)*J ≤
      deriv (deriv (fun t => relativeKernelCost s
        (mean (coarseRay (doubleIndex n) U B t) l) (coarseRay n V A t l))) 0 := by
  let v := fun t => coarseRay n V A t l
  let F := fun t => coarseRay (doubleIndex n) U B t
  let P := fun i t => quaternion (path (F t) l i)
  let a := fun i : PathIndex => ‖B (cellPoint l.1 i,l.2)‖ +
    ‖B (cellPoint l.1 i+step l.2,l.2)‖
  have hj (e : Link 4 (doubleIndex n)) :
      UnitCurveJet (fun t => quaternion (F t e)) 0 ‖B e‖ := by
    simpa only [F, coarseRay_eq_linkGeodesic] using unitCurveJet_linkGeodesic (U e) (B e) 0
  have hP (i : PathIndex) : UnitCurveJet (P i) 0 (a i) := by
    simp only [P, path_eq_gaugeFix_pair, F, coarseRay_rooted n U B hU hB, quaternion_mul]
    exact (hj _).mul (hj _)
  have hv : UnitCurveJet (fun t => quaternion (v t)) 0 ‖A l‖ := by
    simpa only [v, coarseRay_eq_linkGeodesic] using unitCurveJet_linkGeodesic (V l) (A l) 0
  have hr := row_second_lower hs P a hP v ‖A l‖ hv
  let q := fun t => quaternion (v t)
  let m := meanCurve P
  let d := rowAlignmentDefect V U l
  let J := rowSpeedMass (fun e => ‖B e‖) l
  have hd : 1-⟪q 0,m 0⟫_ℝ = d := by
    have hF : F 0 = U := by funext e; simp [F, coarseRay_eq_linkGeodesic, linkGeodesic, expChart_zero]
    have hv₀ : v 0 = V l := by simp [v, coarseRay_eq_linkGeodesic, linkGeodesic, expChart_zero]
    change 1 - pairing (v 0) (mean (F 0) l) = _
    rw [hF, hv₀]
    rfl
  dsimp only at hr
  change s*‖deriv q 0-deriv m 0‖^2 - 2*s*Real.sqrt (1-⟪q 0,m 0⟫_ℝ)*‖A l‖^2 -
    (32+17*s*(1-⟪q 0,m 0⟫_ℝ)+2*s*Real.sqrt (1-⟪q 0,m 0⟫_ℝ))*J ≤ _ at hr
  rw [hd] at hr
  have hm : ‖deriv m 0‖^2 ≤ J := (meanCurve_jet_bounds P a 0 hP).1
  have hnorm : (1/2 : ℝ)*‖A l‖^2 - J ≤ ‖deriv q 0-deriv m 0‖^2 := by
    have hvel : ‖deriv q 0‖ = ‖A l‖ := coarseRay_speed n V A l
    have ht := norm_add_sq_real (deriv m 0) (deriv q 0-deriv m 0)
    rw [show deriv m 0+(deriv q 0-deriv m 0)=deriv q 0 by abel, hvel] at ht
    have hip := real_inner_le_norm (deriv m 0) (deriv q 0-deriv m 0)
    nlinarith only [ht, hip, hm, sq_nonneg (‖deriv m 0‖-‖deriv q 0-deriv m 0‖)]
  change (s/2-2*s*Real.sqrt d)*‖A l‖^2 - (s+32+17*s*d+2*s*Real.sqrt d)*J ≤ _
  exact (show _ ≤ _ from by nlinarith only [mul_le_mul_of_nonneg_left hnorm hs]).trans hr

open SU2WilsonAveragedKernelStack (kernelCost)
open SU2WilsonAveragedLaplace (History finestField historyCost_zero historyCost_succ)

private def stepCost (n : ℕ) (s : ℝ) (V : Field n) (U : Field (doubleIndex n)) : ℝ :=
  ∑ l, relativeKernelCost s (mean U l) (V l)

/-- Assemble the existing history from its layer fields, starting at level one. -/
def assembleHistory (n : ℕ) (U : (k : ℕ) → Field (scaleIndex n k)) :
    (j : ℕ) → History n j
  | 0 => U 1
  | j+1 => (U (j+2), assembleHistory n U j)

private lemma finestField_assembleHistory (n j : ℕ) (U : (k : ℕ) → Field (scaleIndex n k)) :
    finestField n j (assembleHistory n U j) = U (j+1) := by
  cases j <;> rfl

private lemma kernelCost_sum (n j : ℕ) (s : ℝ) (U : (k : ℕ) → Field (scaleIndex n k)) :
    kernelCost n j s (U 0) (assembleHistory n U j) =
      ∑ k ∈ range (j+1), stepCost (scaleIndex n k) s (U k) (U (k+1)) := by
  induction j with
  | zero =>
    rw [kernelCost, historyCost_zero]
    simp [jointCost, finestField, assembleHistory, scaleIndex, stepCost]
  | succ j ih =>
    rw [sum_range_succ, ← ih, kernelCost, historyCost_succ, kernelCost]
    rw [finestField_assembleHistory n (j+1) U, finestField_assembleHistory n j U]
    simp only [jointCost, one_mul, scaleIndex, stepCost, assembleHistory]
    simp only [finestField_assembleHistory]
    ring

private lemma step_row_smooth (n : ℕ) (s : ℝ) (V : Field n) (U : Field (doubleIndex n))
    (A : Link 4 n → Vector) (B : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) :
    ContDiff ℝ 2 (fun t => relativeKernelCost s
      (mean (coarseRay (doubleIndex n) U B t) l) (coarseRay n V A t l)) := by
  have h (e : Link 4 (doubleIndex n)) :
      ContDiff ℝ 2 (fun t => quaternion (coarseRay (doubleIndex n) U B t e)) := by
    simpa only [coarseRay_eq_linkGeodesic] using
      (unitCurveJet_linkGeodesic (U e) (B e) 0).smooth
  apply row_smooth _ _ s
  · simpa only [coarseRay_eq_linkGeodesic] using (unitCurveJet_linkGeodesic (V l) (A l) 0).smooth
  · exact contDiff_meanCurve (fun i t => quaternion (path (coarseRay (doubleIndex n) U B t) l i))
      (fun i => contDiff_path (coarseRay (doubleIndex n) U B) h l i)

/-- The coefficient of the alignment defect in the native-motion Hessian bound. -/
def rowDefectMass {n : ℕ} (A : Link 4 n → Vector)
    (B : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) : ℝ :=
  64*‖A l‖^2 + 81*rowSpeedMass (fun e => ‖B e‖) l

private lemma sqrt_le_linear {d : ℝ} (hd : 0 ≤ d) : Real.sqrt d ≤ 32*d + 1/128 := by
  nlinarith only [sq_nonneg (Real.sqrt d-1/64), Real.sq_sqrt hd]

private lemma step_second_lower (n : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (V : Field n) (U : Field (doubleIndex n))
    (A : Link 4 n → Vector) (B : Link 4 (doubleIndex n) → Vector)
    (hU : ∀ e, IsTree e → U e = 1) (hB : ∀ e, IsTree e → B e = 0) :
    (31*s/64)*(∑ l, ‖A l‖^2) - (65*s/256+8)*(∑ e, ‖B e‖^2) -
      s*(∑ l, rowAlignmentDefect V U l * rowDefectMass A B l) ≤
      deriv (deriv (fun t => stepCost n s
        (coarseRay n V A t) (coarseRay (doubleIndex n) U B t))) 0 := by
  let F (l : Link 4 n) (t : ℝ) := relativeKernelCost s
    (mean (coarseRay (doubleIndex n) U B t) l) (coarseRay n V A t l)
  have hrow (l : Link 4 n) :
      (31*s/64)*‖A l‖^2 - (65*s/64+32)*rowSpeedMass (fun e => ‖B e‖) l -
        s*(rowAlignmentDefect V U l * rowDefectMass A B l) ≤ deriv (deriv (F l)) 0 := by
    have h := rooted_row_second_lower hs V U A B hU hB l
    dsimp only at h
    have hp := mul_le_mul_of_nonneg_left (sqrt_le_linear (rowAlignmentDefect_nonneg V U l))
      (by positivity : 0 ≤ 2*s)
    have hJ : 0 ≤ rowSpeedMass (fun e => ‖B e‖) l := by unfold rowSpeedMass; positivity
    unfold rowDefectMass
    nlinarith only [h, mul_le_mul_of_nonneg_right hp (sq_nonneg ‖A l‖),
      mul_le_mul_of_nonneg_right hp hJ]
  have h := sum_le_sum (s := univ) (fun l _ => hrow l)
  simp only [sum_sub_distrib, ← mul_sum] at h
  have hJ := mul_le_mul_of_nonneg_left (sum_rowSpeedMass_le (fun e => ‖B e‖))
    (by positivity : 0 ≤ 65*s/64+32)
  change _ ≤ deriv (deriv (fun t => ∑ l, F l t)) 0
  rw [deriv2_sum F (fun l => (step_row_smooth n s V U A B l).contDiffAt)]
  nlinarith only [h, hJ]

private lemma deriv2_sum_range (N : ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ k < N, ContDiffAt ℝ 2 (f k) 0) :
    deriv (deriv (fun t => ∑ k ∈ range N, f k t)) 0 =
      ∑ k ∈ range N, deriv (deriv (f k)) 0 := by
  simp_rw [← Fin.sum_univ_eq_sum_range]
  exact deriv2_sum (fun k : Fin N => f k) (fun k => hf k k.isLt)

/-- The actual native-ray second derivative of the exact normalized kernel product cost. -/
def stackSecond (n j : ℕ) (s : ℝ) (U : (k : ℕ) → Field (scaleIndex n k))
    (A : (k : ℕ) → Link 4 (scaleIndex n k) → Vector) : ℝ :=
  let V (t : ℝ) (k : ℕ) := coarseRay (scaleIndex n k) (U k) (A k) t
  deriv (deriv (fun t => kernelCost n j s (V t 0) (assembleHistory n (V t) j))) 0

/-- The exact finite kernel history has a lower Hessian bound with a local
defect sum, and separate counting masses for the two ends of each step.
In particular the theorem places no regularity condition on the fields. -/
theorem kernel_stack_second_lower (n j : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (U : (k : ℕ) → Field (scaleIndex n k))
    (A : (k : ℕ) → Link 4 (scaleIndex n k) → Vector)
    (hU : ∀ k < j+1, ∀ e, IsTree e → U (k+1) e = 1)
    (hA : ∀ k < j+1, ∀ e, IsTree e → A (k+1) e = 0) :
    let M (k : ℕ) := ∑ l, ‖A k l‖^2
    let D := ∑ k ∈ range (j+1), ∑ l,
      rowAlignmentDefect (U k) (U (k+1)) l * rowDefectMass (A k) (A (k+1)) l
    (31*s/64)*(∑ k ∈ range (j+1), M k) - (65*s/256+8)*(∑ k ∈ range (j+1), M (k+1)) - s*D ≤
      stackSecond n j s U A := by
  let V (t : ℝ) (k : ℕ) := coarseRay (scaleIndex n k) (U k) (A k) t
  let F (k : ℕ) (t : ℝ) := stepCost (scaleIndex n k) s (V t k) (V t (k+1))
  have hf (k : ℕ) : ContDiffAt ℝ 2 (F k) 0 := by
    unfold F stepCost
    exact (ContDiff.sum fun l _ =>
      step_row_smooth (scaleIndex n k) s (U k) (U (k+1)) (A k) (A (k+1)) l).contDiffAt
  have he : (fun t => kernelCost n j s (V t 0) (assembleHistory n (V t) j)) =
      fun t => ∑ k ∈ range (j+1), F k t :=
    funext (fun t => kernelCost_sum n j s (V t))
  dsimp only [stackSecond]
  rw [he, deriv2_sum_range _ F (fun k _ => hf k)]
  have hstep (k : ℕ) (hk : k < j+1) :
      (31*s/64)*(∑ l, ‖A k l‖^2) - (65*s/256+8)*(∑ e, ‖A (k+1) e‖^2) -
        s*(∑ l, rowAlignmentDefect (U k) (U (k+1)) l * rowDefectMass (A k) (A (k+1)) l) ≤
        deriv (deriv (F k)) 0 :=
    step_second_lower (scaleIndex n k) hs (U k) (U (k+1)) (A k) (A (k+1)) (hU k hk) (hA k hk)
  have h := sum_le_sum (s := range (j+1)) (fun k hk => hstep k (mem_range.mp hk))
  simpa only [sum_sub_distrib, ← mul_sum] using h

private lemma rowDefectMass_nonneg {n : ℕ} (A : Link 4 n → Vector)
    (B : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) : 0 ≤ rowDefectMass A B l := by
  unfold rowDefectMass rowSpeedMass
  positivity

/-- Mean contact reserve with both endpoint motions zero. Smallness is a
one-row first-moment condition under the complete chosen law. Every field
in the law, including any with zero means, contributes to the expectation. -/
theorem kernel_stack_mean_reserve {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n j : ℕ) {s : ℝ} (hs : 128 ≤ s)
    (U : Ω → (k : ℕ) → Field (scaleIndex n k))
    (A : (k : ℕ) → Link 4 (scaleIndex n k) → Vector)
    (hU : ∀ x k, k < j+1 → ∀ e, IsTree e → U x (k+1) e = 1)
    (hA : ∀ k < j+1, ∀ e, IsTree e → A (k+1) e = 0)
    (h₀ : A 0 = 0) (h₁ : A (j+1) = 0)
    (hInt : ∀ k < j+1, ∀ l, Integrable
      (fun x => rowAlignmentDefect (U x k) (U x (k+1)) l) μ)
    (hMean : ∀ k < j+1, ∀ l, rowDefectMass (A k) (A (k+1)) l ≠ 0 →
      (∫ x, rowAlignmentDefect (U x k) (U x (k+1)) l ∂μ) ≤ 1/4096)
    (hContact : Integrable (fun x => stackSecond n j s (U x) A) μ) :
    (s/8)*(∑ k ∈ range (j+1), ∑ l, ‖A k l‖^2) ≤
      ∫ x, stackSecond n j s (U x) A ∂μ := by
  have hs₀ : 0 ≤ s := le_trans (by norm_num) hs
  let M (k : ℕ) := ∑ l, ‖A k l‖^2
  let T := ∑ k ∈ range (j+1), M k
  let d (k : ℕ) (l : Link 4 (scaleIndex n k)) (x : Ω) :=
    rowAlignmentDefect (U x k) (U x (k+1)) l
  let b (k : ℕ) (l : Link 4 (scaleIndex n k)) := rowDefectMass (A k) (A (k+1)) l
  let D (x : Ω) := ∑ k ∈ range (j+1), ∑ l, d k l x * b k l
  have hm₀ : M 0 = 0 := by simp [M, h₀]
  have hm₁ : M (j+1) = 0 := by simp [M, h₁]
  have hT : (∑ k ∈ range (j+1), M (k+1)) = T := by
    have he : ∑ k ∈ range (j+1+1), M k = T := by rw [sum_range_succ, hm₁, add_zero]
    rw [sum_range_succ', hm₀, add_zero] at he
    exact he
  have hIntRow (k : ℕ) (hk : k < j+1) (l : Link 4 (scaleIndex n k)) :
      Integrable (fun x => d k l x * b k l) μ := (hInt k hk l).mul_const _
  have hIntStep (k : ℕ) (hk : k < j+1) : Integrable (fun x => ∑ l, d k l x * b k l) μ :=
    integrable_finsetSum univ (fun l _ => hIntRow k hk l)
  have hIntD : Integrable D μ := integrable_finsetSum _ (fun k hk => hIntStep k (mem_range.mp hk))
  have hbudget (k : ℕ) : (∑ l, b k l) ≤ 64*M k + (81/4)*M (k+1) := by
    simp only [b, rowDefectMass, sum_add_distrib, ← mul_sum]
    let J := ∑ l : Link 4 (scaleIndex n k), rowSpeedMass (fun e => ‖A (k+1) e‖) l
    have h : J ≤ (1/4)*M (k+1) := sum_rowSpeedMass_le (n := scaleIndex n k) (fun e => ‖A (k+1) e‖)
    change 64*M k+81*J ≤ 64*M k+(81/4)*M (k+1)
    linarith only [h]
  have hD : (∫ x, D x ∂μ) ≤ (337/16384)*T := by
    unfold D
    rw [integral_finsetSum _ (fun k hk => hIntStep k (mem_range.mp hk))]
    have he (k : ℕ) (hk : k < j+1) :
        (∫ x, ∑ l, d k l x * b k l ∂μ) ≤ (1/4096)*(64*M k+(81/4)*M (k+1)) := by
      rw [integral_finsetSum _ (fun l _ => hIntRow k hk l)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hbudget k) (by norm_num))
      rw [mul_sum]
      apply sum_le_sum
      intro l _
      rw [integral_mul_const]
      by_cases hb : b k l = 0
      · simp only [hb, mul_zero, le_rfl]
      · exact mul_le_mul_of_nonneg_right (hMean k hk l hb) (rowDefectMass_nonneg _ _ _)
    have h := sum_le_sum (s := range (j+1)) (fun k hk => he k (mem_range.mp hk))
    simp only [← mul_sum, sum_add_distrib] at h
    change _ ≤ (1/4096)*(64*T+(81/4)*(∑ k ∈ range (j+1), M (k+1))) at h
    rw [hT] at h
    exact h.trans_eq (by ring)
  let C := (59*s/256-8)*T
  have hpoint (x : Ω) : C - s*D x ≤ stackSecond n j s (U x) A := by
    have hx := kernel_stack_second_lower n j hs₀ (U x) A (hU x) hA
    dsimp only at hx
    change (31*s/64)*T-(65*s/256+8)*(∑ k ∈ range (j+1), M (k+1))-s*D x ≤ _ at hx
    rw [hT] at hx
    dsimp only [C]
    linarith only [hx]
  have hcontact := integral_mono ((integrable_const C).sub (hIntD.const_mul s)) hContact hpoint
  change (∫ x, C-s*D x ∂μ) ≤ ∫ x, stackSecond n j s (U x) A ∂μ at hcontact
  rw [integral_sub (integrable_const C) (hIntD.const_mul s), integral_const_mul s D,
    integral_const C, probReal_univ, one_smul] at hcontact
  change (s/8)*T ≤ _
  have hpos : 0 ≤ T :=
    sum_nonneg fun k _ => sum_nonneg fun l _ => sq_nonneg ‖A k l‖
  have hrate : (s/8)*T ≤ C-s*((337/16384)*T) := by
    dsimp only [C]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs) hpos, hpos]
  exact hrate.trans ((sub_le_sub_left (mul_le_mul_of_nonneg_left hD hs₀) C).trans hcontact)

end Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedKernelHessian
