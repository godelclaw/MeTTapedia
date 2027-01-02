/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonFiniteKernelExtraction
import Mettapedia.QuantumTheory.YangMills.WilsonCrossingContact
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedKernelHessian

/-!
# The global force error of the finite-width Wilson kernel

The retained finite-width normalizer coefficient and the squared link
mismatch give two explicit derivative terms. The residual force gains
three powers of the root mean square path disagreement. The bound
includes zero path means and arbitrary output links.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Finset MeasureTheory
open scoped Classical InnerProductSpace Quaternion Topology ContDiff

namespace Mettapedia.QuantumTheory.YangMills.WilsonKernelForceRemainder

open SU2WilsonBlockPilot (SU2)
open SU2WilsonCoordinates (Vector quaternion quaternion_mul expChart expChart_zero)
open StrongCouplingCrossing (Link step)
open WilsonDyadicGeometry (doubleIndex)
open SU2WilsonAveragedPaths (path mean)
open SU2WilsonAveragedCurvature (PathIndex)
open SU2WilsonAveragedClassical (relativeKernelCost)
open SU2WilsonAveragedHessian (radialMean radialMean_le_one meanCurve)
open SU2WilsonAveragedThermalResponse (radialMean_nonneg)
open SU2WilsonAveragedNormalizerHessian (UnitCurveJet pathBudget unitCurveJet_path
  meanCurve_jet_bounds deriv_norm_sq_le)
open WilsonFiniteKernelExtraction (coefficient retained remainder radial split remainder_eq
  contDiff_remainder hasDerivAt_radial abs_deriv_radial_le mean_inner_speed_le)

/-- The exact retained-normalizer coefficient cancels the linear radial
force at the aligned radius. The remaining radial rate is bounded
also on the small-radius part of the unit ball. -/
theorem abs_radial_deriv_le_width {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    |deriv (radial s) r| ≤ s := by
  have he : deriv (radial s) r = s * (radialMean s r - r * radialMean s 1) := by
    rw [(hasDerivAt_radial s r).deriv]
    unfold coefficient
    ring
  have h₁ := radialMean_nonneg hs hr
  have h₂ := radialMean_le_one s r
  have h₃ := mul_nonneg hr (radialMean_nonneg hs zero_le_one)
  have h₄ := mul_le_one₀ hr₁ (radialMean_nonneg hs zero_le_one) (radialMean_le_one s 1)
  rw [he, abs_mul, abs_of_nonneg hs]
  exact (mul_le_mul_of_nonneg_left (abs_le.mpr (by constructor <;> linarith)) hs).trans_eq (mul_one _)

private theorem fderiv_remainder_zero (s : ℝ) (d : ℍ) :
    fderiv ℝ (remainder s) 0 d = 0 := by
  have hd := ((contDiff_remainder s 1).differentiable (by decide) (0 : ℍ)).hasFDerivAt
  have hneg : HasFDerivAt (fun q : ℍ => -q) (-(ContinuousLinearMap.id ℝ ℍ)) 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) (0 : ℍ)).neg
  have hd' : HasFDerivAt (remainder s) (fderiv ℝ (remainder s) 0) (-(0:ℍ)) := by
    simpa only [neg_zero] using hd
  have h₀ := hd'.comp 0 hneg
  have he : remainder s ∘ (fun q : ℍ => -q) = remainder s :=
    funext fun q => by simp only [Function.comp_apply, remainder_eq, norm_neg]
  rw [he] at h₀
  have h := DFunLike.congr_fun (hd.unique h₀) d
  simp only [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg] at h
  linarith only [h]

private theorem hasDerivAt_remainder_radius {f : ℝ → ℍ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hne : f x ≠ 0) (s : ℝ) :
    HasDerivAt (fun t => remainder s (f t))
      (deriv (radial s) ‖f x‖ * deriv (fun t => ‖f t‖) x) x := by
  have hn := SU2WilsonAveragedHessian.hasDerivAt_norm hf.hasDerivAt hne
  have hr := (hasDerivAt_radial s ‖f x‖).comp x hn
  simpa only [Function.comp_def, remainder_eq, (hasDerivAt_radial s _).deriv, hn.deriv] using hr

/-- The squared score of the exact remainder is cubic in the path
dispersion. The estimate holds at every mean radius, including zero. -/
theorem remainder_meanCurve_first_sq_le
    (P : PathIndex → ℝ → ℍ) (a : PathIndex → ℝ) (x : ℝ)
    (hP : ∀ ε, UnitCurveJet (P ε) x (a ε)) {s : ℝ} (hs : 0 ≤ s) :
    (deriv (fun t => remainder s (meanCurve P t)) x)^2 ≤
      4 * (s + 424)^2 * (1 - ‖meanCurve P x‖^2)^3 * ((1 / 16 : ℝ) * ∑ ε, a ε ^ 2) := by
  let m := meanCurve P
  let r := ‖m x‖
  let A : ℝ := (1 / 16 : ℝ) * ∑ ε, a ε ^ 2
  have hA : 0 ≤ A := mul_nonneg (by norm_num) (sum_nonneg (fun _ _ => sq_nonneg _))
  have hr₀ : 0 ≤ r := norm_nonneg _
  have hr₁ : r ≤ 1 := SU2WilsonAveragedCurvature.norm_average_le_one
    (fun ε => P ε x) (fun ε => (hP ε).unit x |>.le)
  have hdisp : 0 ≤ 1 - r^2 := by nlinarith only [hr₀,hr₁]
  have hm := (SU2WilsonAveragedHessian.contDiff_meanCurve P (fun ε => (hP ε).smooth)).differentiable
    (by norm_num)
  change (deriv (fun t => remainder s (m t)) x)^2 ≤ 4*(s+424)^2*(1-r^2)^3*A
  by_cases hzero : m x = 0
  · have hd := ((contDiff_remainder s 1).differentiable (by decide) (m x)).hasFDerivAt
    have he := (hd.comp_hasDerivAt x (hm x).hasDerivAt).deriv
    change deriv (fun t => remainder s (m t)) x = _ at he
    rw [he,hzero,fderiv_remainder_zero]
    simp [hzero, r]
    positivity
  have hd := (hasDerivAt_remainder_radius (hm x) hzero s).deriv
  rw [hd,mul_pow]
  let v := deriv (fun t => ‖m t‖) x
  change (deriv (radial s) r)^2 * v^2 ≤ _
  by_cases hhalf : (1/2:ℝ) ≤ r
  · have hspeed := mean_inner_speed_le P a x hP
    have hpos : 0 < r := by linarith only [hhalf]
    have hder := (SU2WilsonAveragedHessian.hasDerivAt_norm (hm x).hasDerivAt hzero).deriv
    change v = ⟪m x,deriv m x⟫_ℝ / r at hder
    have hspeed₁ : v^2 ≤ 4*(1-r^2)*A := by
      rw [hder,div_pow]
      apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
      have hfac : 1 ≤ 4*r^2 := by nlinarith only [hhalf]
      have hh := mul_le_mul_of_nonneg_right hfac (mul_nonneg hdisp hA)
      change ⟪m x,deriv m x⟫_ℝ^2 ≤ (1-r^2)*A at hspeed
      nlinarith only [hh,hspeed]
    have hf := abs_deriv_radial_le hs hhalf hr₁
    have hδ : 1-r ≤ 1-r^2 := by nlinarith only [mul_nonneg hr₀ (sub_nonneg.mpr hr₁)]
    have hc : 0 ≤ s+424 := by positivity
    have hf' : (deriv (radial s) r)^2 ≤ ((s+424)*(1-r^2))^2 := by
      rw [←sq_abs (deriv (radial s) r)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf.trans (mul_le_mul_of_nonneg_left hδ hc)) 2
    calc
      _ ≤ ((s+424)*(1-r^2))^2 * (4*(1-r^2)*A) :=
        mul_le_mul hf' hspeed₁ (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  · have hspeed : v^2 ≤ A :=
      (deriv_norm_sq_le hm hzero).trans (meanCurve_jet_bounds P a x hP).1
    have hβ : (deriv (radial s) r)^2 ≤ s^2 := by
      rw [←sq_abs (deriv (radial s) r)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_radial_deriv_le_width hs hr₀ hr₁) 2
    have hδ : (3/4:ℝ) ≤ 1-r^2 := by nlinarith only [hr₀, not_le.mp hhalf]
    have hC : 1 ≤ 4*(1-r^2)^3 := by
      have hh := pow_le_pow_left₀ (show (0:ℝ) ≤ 3/4 by norm_num) hδ 3
      nlinarith only [hh]
    have hβ' : s^2 ≤ (s+424)^2 :=
      pow_le_pow_left₀ hs (by linarith) 2
    calc
      _ ≤ s^2 * A := mul_le_mul hβ hspeed (sq_nonneg _) (sq_nonneg _)
      _ ≤ (s+424)^2 * A := mul_le_mul_of_nonneg_right hβ' hA
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (s+424)) hA)
        linarith only [show 1*((s+424)^2*A)≤(4*(1-r^2)^3)*((s+424)^2*A) from hh,
          show (4*(1-r^2)^3)*((s+424)^2*A)=4*(s+424)^2*(1-r^2)^3*A by ring]

/-- Actual ordered common-endpoint paths furnish the local dispersion
and the directional budget of the globally defined score. -/
theorem remainder_path_first_sq_le {n : ℕ}
    (U : ℝ → Link 4 (doubleIndex n) → SU2) (a : Link 4 (doubleIndex n) → ℝ) (x : ℝ)
    (hU : ∀ e, UnitCurveJet (fun t => quaternion (U t e)) x (a e))
    {s : ℝ} (hs : 0 ≤ s) (l : Link 4 n) :
    (deriv (fun t => remainder s (mean (U t) l)) x)^2 ≤
      4 * (s + 424)^2 * (1 - ‖mean (U x) l‖^2)^3 *
        ((1 / 16 : ℝ) * ∑ ε : PathIndex, (pathBudget a l ε)^2) :=
  remainder_meanCurve_first_sq_le (fun ε t => quaternion (path (U t) l ε))
    (fun ε => pathBudget a l ε) x (fun ε => unitCurveJet_path U a x hU l ε) hs

/-! ## Exact normalized score -/

/-- The three derivative terms of one actual normalized kernel. -/
def rowForce (s : ℝ) (v : ℝ → SU2) (m : ℝ → ℍ) (x : ℝ) : ℝ :=
  s * ⟪quaternion (v x) - m x, deriv (fun t => quaternion (v t)) x - deriv m x⟫_ℝ -
    coefficient s * ⟪m x,deriv m x⟫_ℝ +
    deriv (fun t => remainder s (m t)) x

/-- The finite-width completion and the mismatch derivative account for
the entire normalized kernel score, with the residual from the same kernel. -/
theorem hasDerivAt_kernelScore (s : ℝ) (v : ℝ → SU2) (m : ℝ → ℍ) (x : ℝ)
    (hv : DifferentiableAt ℝ (fun t => quaternion (v t)) x)
    (hm : DifferentiableAt ℝ m x) :
    HasDerivAt (fun t => relativeKernelCost s (m t) (v t)) (rowForce s v m x) x := by
  have hq := hv.hasDerivAt.fun_sub hm.hasDerivAt
  have hm' := hm.hasDerivAt.inner ℝ hm.hasDerivAt
  have hq' := hq.inner ℝ hq
  simp only [real_inner_self_eq_norm_sq] at hm' hq'
  have hr := (((contDiff_remainder s 1).differentiable (by decide) (m x)).hasFDerivAt.comp_hasDerivAt
    x hm.hasDerivAt)
  have hr' : HasDerivAt (fun t => remainder s (m t)) (deriv (fun t => remainder s (m t)) x) x :=
    hr.differentiableAt.hasDerivAt
  have hh := ((hq'.const_mul (s/2)).fun_add
    (((hasDerivAt_const x (1:ℝ)).fun_sub hm').const_mul (coefficient s/2))).fun_add hr'
  have he (t : ℝ) := split s (m t) (v t)
  simp only [retained] at he
  simp_rw [he]
  refine hh.congr_deriv ?_
  unfold rowForce
  rw [real_inner_comm (m x) (deriv m x),
    real_inner_comm (quaternion (v x) - m x) (deriv (fun t => quaternion (v t)) x - deriv m x)]
  ring

open WilsonCrossingContact (heldWeight translateField)
open SU2WilsonAveragedBlock (Field density density_pos)
open SU2WilsonAveragedNormalizerHessian (unitCurveJet_linkGeodesic linkGeodesic contDiff_mean_curve)
open WilsonRegionalMinimum (wilsonPrefix wilsonPrefix_pos)
open WilsonCrossingPrior (wilsonPrefix_zero_apply wilsonPrefix_succ hasDerivAt_negLogCoarseDensity_output)

private theorem unitCurveJet_translateField {n : ℕ} (X : Field n) (b : Link 4 n → Vector)
    (e : Link 4 n) (x : ℝ) :
    UnitCurveJet (fun t => quaternion (translateField X b t e)) x ‖b e‖ := by
  simpa only [linkGeodesic, mul_one, zero_add, translateField, quaternion_mul] using
    (UnitCurveJet.const (X e) x).mul (unitCurveJet_linkGeodesic 1 (b e) x)

/-- The force bound applies to the same right translations used in the
held-score Haar identity. The path budget counts the ordered connectors. -/
theorem remainder_translate_first_sq_le {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (X : Field (doubleIndex n)) (b : Link 4 (doubleIndex n) → Vector) (l : Link 4 n) :
    (deriv (fun t => remainder s (mean (translateField X b t) l)) 0)^2 ≤
      4 * (s + 424)^2 * (1 - ‖mean X l‖^2)^3 *
        ((1 / 16 : ℝ) * ∑ ε : PathIndex, (pathBudget (fun e => ‖b e‖) l ε)^2) := by
  have h := remainder_path_first_sq_le (translateField X b) (fun e => ‖b e‖) 0
    (fun e => unitCurveJet_translateField X b e 0) hs l
  have he : translateField X b 0 = X := by
    funext e
    simp only [translateField, zero_smul, expChart_zero, mul_one]
  rwa [he] at h

theorem hasDerivAt_densityForce {n : ℕ} (s : ℝ) (V : ℝ → Field n)
    (X : ℝ → Field (doubleIndex n)) (t : ℝ)
    (hV : ∀ e, DifferentiableAt ℝ (fun u => quaternion (V u e)) t)
    (hX : ∀ e, ContDiff ℝ 2 (fun u => quaternion (X u e))) :
    HasDerivAt (fun u => -Real.log (density n s (V u, X u)))
      (∑ l : Link 4 n,rowForce s (fun u => V u l) (fun u => mean (X u) l) t) t := by
  let m (l : Link 4 n) (u : ℝ) := mean (X u) l
  let v (l : Link 4 n) (u : ℝ) := V u l
  have hd (l : Link 4 n) :=
    hasDerivAt_kernelScore s (v l) (m l) t (hV l)
      ((contDiff_mean_curve X hX l).differentiable (by norm_num) t)
  have h := (HasDerivAt.fun_sum (u := (univ : Finset (Link 4 n))) fun l _ => hd l).sub_const
    (∑ _ : Link 4 n, Real.log (SU2WilsonAveragedKernel.rho s 1 1))
  have he (u : ℝ) :
      (∑ l : Link 4 n, relativeKernelCost s (m l u) (v l u)) -
        (∑ _ : Link 4 n, Real.log (SU2WilsonAveragedKernel.rho s 1 1)) =
      -Real.log (density n s (V u, X u)) := by
    rw [SU2WilsonAveragedFiniteEnergy.log_density_eq_sum]
    simp only [relativeKernelCost, Finset.sum_add_distrib, Finset.sum_neg_distrib, add_sub_cancel_right, m, v]
  rw [funext he] at h
  exact h

private theorem differentiableAt_wilsonPrefixCost (n h : ℕ) (β : ℝ)
    (Y : ℝ → Field (doubleIndex (doubleIndex n))) (t : ℝ)
    (hY : ∀ e, ContDiff ℝ 2 (fun u => quaternion (Y u e))) :
    DifferentiableAt ℝ (fun u => -Real.log (wilsonPrefix n h β (Y u))) t := by
  cases h with
  | zero =>
    simp_rw [wilsonPrefix_zero_apply, Real.log_exp, neg_mul, neg_neg]
    exact ((SU2WilsonAveragedSmallFieldHessian.wilsonCurve_contDiff Y hY).differentiable
      (by norm_num) t).const_mul β
  | succ h =>
    rw [wilsonPrefix_succ]
    exact (hasDerivAt_negLogCoarseDensity_output (4*β) (wilsonPrefix (doubleIndex n) h β)
      (wilsonPrefix_pos _ _ _) Y hY t).differentiableAt

/-- The exact score tested by the held Ward identity. The preceding
generated interaction and both finite-width normalizers are retained. -/
theorem hasDerivAt_wilsonHeldForce {n : ℕ} (h : ℕ) (β : ℝ) (U : Field n)
    (X : Field (doubleIndex n)) (b : Link 4 (doubleIndex n) → Vector)
    (Y : Field (doubleIndex (doubleIndex n))) (c : Link 4 (doubleIndex (doubleIndex n)) → Vector) :
    let s := 4 * β
    let X' := translateField X b
    let Y' := translateField Y c
    let W := wilsonPrefix n h β
    HasDerivAt (fun t => -Real.log (heldWeight s U W (X' t,Y' t)))
      (deriv (fun t => -Real.log (W (Y' t))) 0 +
        (∑ e : Link 4 (doubleIndex n),rowForce s (fun t => X' t e) (fun t => mean (Y' t) e) 0) +
        (∑ l : Link 4 n,rowForce s (fun _ => U l) (fun t => mean (X' t) l) 0)) 0 := by
  intro s X' Y' W
  have hX (e : Link 4 (doubleIndex n)) : ContDiff ℝ 2 (fun t => quaternion (X' t e)) :=
    (unitCurveJet_translateField X b e 0).smooth
  have hY (e : Link 4 (doubleIndex (doubleIndex n))) : ContDiff ℝ 2 (fun t => quaternion (Y' t e)) :=
    (unitCurveJet_translateField Y c e 0).smooth
  have hW := (differentiableAt_wilsonPrefixCost n h β Y' 0 hY).hasDerivAt
  have hprior := hasDerivAt_densityForce s X' Y' 0
    (fun e => (hX e).differentiable (by norm_num) 0) hY
  have hin := hasDerivAt_densityForce s (fun _ => U) X' 0
    (fun _ => differentiableAt_const _) hX
  have he (t : ℝ) :
      -Real.log (W (Y' t)) + -Real.log (density (doubleIndex n) s (X' t,Y' t)) +
        -Real.log (density n s (U,X' t)) = -Real.log (heldWeight s U W (X' t,Y' t)) := by
    unfold heldWeight
    simp only [ContinuousMap.coe_mk]
    rw [Real.log_mul (mul_pos (wilsonPrefix_pos n h β _) (density_pos _ _ _)).ne'
      (density_pos _ _ _).ne', Real.log_mul (wilsonPrefix_pos n h β _).ne' (density_pos _ _ _).ne']
    ring
  have ha := (hW.fun_add hprior).fun_add hin
  rw [funext he] at ha
  exact ha

/-! ## A localized moment under the full generated law -/

open SU2WilsonAveragedPaths (continuous_mean norm_mean_le)
open SU2WilsonAveragedKernel (abs_pairing_le)
open WilsonCrossingContact (hasDerivAt_rootedMeanRate translateField_rooted rootedMeanRate pathRate)
open SU2WilsonAveragedRelativeEntropy (coarsestField)
open SU2WilsonAveragedFixedRoot (fixedRootMap)
open SU2WilsonAveragedRootedHistory (NoiseConfig NoiseIndex)
open SU2WilsonAveragedRooted (RootConfig RootIndex rootedSection continuous_rootedSection sum_cells_pair)
open SU2WilsonAveragedLines (selectedMeanSupport card_selectedMeanSupport_le
  selected_mean_alignment_defect_le olderField olderIndex olderField_fixedRootMap)
open WilsonHistoryCollarConcentration (selectedPotential continuous_selectedPotential
  selectedPotential_nonneg pinnedLaw pinnedLaw_probability pinned_curved_local_exponential_moment
  curvedNoiseSourceRate curvedNoiseSourceRate_pos curvedShellBudget)
open WilsonBlockGauge (IsTree gaugeFix referenceLift)
open WilsonBoundaryScoreForcing (coarsestIndex)
open SU2WilsonBlockIntegration (potential)

/-- The relative rooted variables on a selected row bound its path
dispersion by half of their total Wilson potential. -/
theorem dispersion_le_selectedPotential {n : ℕ} (V : Field n) (u : RootConfig n)
    (l : Link 4 n) :
    1 - ‖mean (rootedSection n V u) l‖^2 ≤
      (1 / 2 : ℝ) * selectedPotential (selectedMeanSupport {l}) u := by
  have h := selected_mean_alignment_defect_le V u ({l} : Finset (Link 4 n))
  rw [sum_singleton] at h
  have hpair :=
    (abs_le.mp (abs_pairing_le (V l) (mean (rootedSection n V u) l))).2
  nlinarith only [h, hpair, sq_nonneg (1 - ‖mean (rootedSection n V u) l‖)]

open SU2WilsonAveragedOddRows (CrossingOffset crossingLink withinLink) in
open SU2WilsonCoordinates (continuous_quaternion imaginary) in
private theorem continuous_rootedForce {n : ℕ} (s : ℝ) (b : Link 4 (doubleIndex n) → Vector)
    (l : Link 4 n) :
    Continuous (fun X : Field (doubleIndex n) =>
      fderiv ℝ (remainder s) (mean X l) (rootedMeanRate X b l)) := by
  have hq (e : Link 4 (doubleIndex n)) : Continuous (fun X : Field (doubleIndex n) => quaternion (X e)) :=
    continuous_quaternion.comp (continuous_apply e)
  have hp (f e : Link 4 (doubleIndex n)) : Continuous
      (fun X : Field (doubleIndex n) => pathRate (X f) (X e) (b f) (b e)) := by
    have h := (((hq f).mul_const (imaginary (b f))).mul (hq e)).add
      (((hq f).mul (hq e)).mul_const (imaginary (b e)))
    exact h
  have hs := continuous_finsetSum (univ : Finset (CrossingOffset l.2)) fun ε _ =>
    (hp (withinLink l ε) (crossingLink l ε)).add
      (hp (crossingLink l ε) (withinLink (l.1 + step l.2,l.2) ε))
  have h := (((contDiff_remainder s 1).continuous_fderiv (by norm_num)).comp
    (continuous_mean l)).clm_apply (hs.const_smul (1/16:ℝ))
  exact h

private theorem rootedForce_eq_deriv {n : ℕ} (s : ℝ) (b : Link 4 (doubleIndex n) → Vector)
    (hb : ∀ e,IsTree e → b e = 0) (l : Link 4 n)
    (X : Field (doubleIndex n)) (hX : gaugeFix X = X) :
    fderiv ℝ (remainder s) (mean X l) (rootedMeanRate X b l) =
      deriv (fun t => remainder s (mean (translateField X b t) l)) 0 := by
  have hd := hasDerivAt_rootedMeanRate X hX b hb l
  have he : translateField X b 0 = X := by
    funext e
    simp only [translateField, zero_smul, expChart_zero, mul_one]
  have hr : HasFDerivAt (remainder s) (fderiv ℝ (remainder s) (mean X l))
      (mean (translateField X b 0) l) := by
    rw [he]
    exact ((contDiff_remainder s 1).differentiable (by norm_num) _).hasFDerivAt
  exact (hr.comp_hasDerivAt (f := fun t => mean (translateField X b t) l) 0 hd).deriv.symm

open MaxwellAveragedBlock (cellPoint)
open SU2WilsonAveragedClassical (path_eq_gaugeFix_pair)
open SU2WilsonAveragedKernelHessian (rowSpeedMass)

/-- A localized direction pays the whole rooted kernel force using its
counting ℓ¹ norm. Each link occurs twice in the complete path sum. -/
theorem sum_sqrt_rowSpeedMass_le {n : ℕ} (a : Link 4 (doubleIndex n) → ℝ)
    (ha : ∀ e, 0 ≤ a e) :
    (∑ l : Link 4 n, Real.sqrt (rowSpeedMass a l)) ≤ (1/2 : ℝ) * ∑ e,a e := by
  let b (l : Link 4 n) (i : PathIndex) :=
    a (cellPoint l.1 i,l.2) + a (cellPoint l.1 i+step l.2,l.2)
  have h (l : Link 4 n) : Real.sqrt (rowSpeedMass a l) ≤ (1/4 : ℝ) * ∑ i,b l i := by
    have h0 (i : PathIndex) : 0 ≤ b l i := add_nonneg (ha _) (ha _)
    have hsum : 0 ≤ ∑ i,b l i := sum_nonneg (fun i _ => h0 i)
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    change (1/16 : ℝ) * (∑ i,(b l i)^2) ≤ ((1/4 : ℝ) * ∑ i,b l i)^2
    have hsq := sum_sq_le_sq_sum_of_nonneg (s := (univ : Finset PathIndex)) (fun i _ => h0 i)
    nlinarith only [hsq]
  calc
    _ ≤ ∑ l,(1/4 : ℝ) * ∑ i,b l i := sum_le_sum (fun l _ => h l)
    _ = _ := by rw [← mul_sum]; unfold b; rw [sum_cells_pair]; ring

/-- The same force bound in a fixed tree gauge counts just the two moving
letters of each of the sixteen ordered paths. -/
theorem remainder_rooted_translate_first_sq_le {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (X : Field (doubleIndex n)) (hX : gaugeFix X = X)
    (b : Link 4 (doubleIndex n) → Vector) (hb : ∀ e, IsTree e → b e = 0) (l : Link 4 n) :
    (deriv (fun t => remainder s (mean (translateField X b t) l)) 0)^2 ≤
      4*(s+424)^2*(1-‖mean X l‖^2)^3*rowSpeedMass (fun e => ‖b e‖) l := by
  let P (i : PathIndex) (t : ℝ) := quaternion (path (translateField X b t) l i)
  let a (i : PathIndex) := ‖b (cellPoint l.1 i,l.2)‖ + ‖b (cellPoint l.1 i+step l.2,l.2)‖
  have hP (i) : UnitCurveJet (P i) 0 (a i) := by
    simp only [P, path_eq_gaugeFix_pair, translateField_rooted X hX b hb, quaternion_mul, a]
    exact (unitCurveJet_translateField X b _ 0).mul (unitCurveJet_translateField X b _ 0)
  have h := remainder_meanCurve_first_sq_le P a 0 hP hs
  change (deriv (fun t => remainder s (mean (translateField X b t) l)) 0)^2 ≤
      4*(s+424)^2*(1-‖mean (translateField X b 0) l‖^2)^3*rowSpeedMass (fun e => ‖b e‖) l at h
  have hzero : translateField X b 0 = X := by
    funext e
    simp only [translateField, zero_smul, expChart_zero, mul_one]
  rwa [hzero] at h

/-- A source on the selected roots of just one row pays the full-law
force moment. The price is polynomial in the source entropy. -/
theorem rooted_remainder_force_mean_sq_of_source {n : ℕ} {ι : Type*} [Fintype ι]
    (μ : Measure (ι → SU2)) [IsProbabilityMeasure μ] (e : RootIndex n ↪ ι)
    (V : Field n) (b : Link 4 (doubleIndex n) → Vector) (hb : ∀ k,IsTree k → b k = 0)
    (l : Link 4 n) {s a h : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (hh : 0 ≤ h)
    (hsource : ∀ S : Finset ι,
      (∫ w, Real.exp (a * selectedPotential S w) ∂μ) ≤ Real.exp (h * S.card)) :
    let X (w : ι → SU2) := rootedSection n V (fun i => w (e i))
    (∫ w, (deriv (fun t => remainder s (mean (translateField (X w) b t) l)) 0)^2 ∂μ) ≤
      (s+424)^2 * rowSpeedMass (fun e => ‖b e‖) l * ((64*h)^3 + 48) / (2*a^3) := by
  intro X
  let S := (selectedMeanSupport ({l} : Finset (Link 4 n))).map e
  let F (w : ι → SU2) := selectedPotential S w
  let G (w : ι → SU2) := fderiv ℝ (remainder s) (mean (X w) l) (rootedMeanRate (X w) b l)
  let J := rowSpeedMass (fun e => ‖b e‖) l
  let K := (s+424)^2*J/(2*a^3)
  have hJ : 0 ≤ J := mul_nonneg (by norm_num) (sum_nonneg (fun _ _ => sq_nonneg _))
  have hK : 0 ≤ K := by positivity
  have hF : Continuous F := continuous_selectedPotential S
  have hX : Continuous X := (continuous_rootedSection n V).comp (continuous_pi fun i => continuous_apply (e i))
  have hG : Continuous G := (continuous_rootedForce s b l).comp hX
  have hg (w) : deriv (fun t => remainder s (mean (translateField (X w) b t) l)) 0 = G w :=
    (rootedForce_eq_deriv s b hb l (X w)
      (SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField _ _ _)).symm
  have hcard : (S.card : ℝ) ≤ 32 := by
    have hc : S.card ≤ 32 := by
      simpa only [S,card_map,card_singleton,mul_one] using card_selectedMeanSupport_le ({l} : Finset (Link 4 n))
    exact_mod_cast hc
  have hE : (∫ w,Real.exp (a*F w-32*h) ∂μ)≤1 := by
    simp_rw [Real.exp_sub,div_eq_mul_inv]
    rw [integral_mul_const]
    have hbnd : (∫ w,Real.exp (a*F w) ∂μ)≤Real.exp (32*h) :=
      (hsource S).trans (Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_left hcard hh).trans_eq (mul_comm _ _)))
    refine (mul_le_mul_of_nonneg_right hbnd (inv_nonneg.mpr (Real.exp_pos _).le)).trans_eq ?_
    exact mul_inv_cancel₀ (Real.exp_ne_zero _)
  have hD (w) : 1 - ‖mean (X w) l‖^2 ≤ F w / 2 := by
    have he : F w = selectedPotential (selectedMeanSupport {l}) (fun i => w (e i)) := by
      unfold F S selectedPotential
      rw [sum_map]
    rw [he]
    exact (dispersion_le_selectedPotential V (fun i => w (e i)) l).trans_eq (by ring)
  have hp (w) : (G w)^2 ≤ K*((64*h)^3 + 48*Real.exp (a*F w-32*h)) := by
    rw [←hg]
    have hforce := remainder_rooted_translate_first_sq_le hs (X w)
      (SU2WilsonAssembly.ScaleTwo.TreeGauge.gaugeFix_sectionField _ _ _) b hb l
    have hdisp : 0 ≤ 1 - ‖mean (X w) l‖^2 := by
      have h₁ := norm_mean_le (X w) l
      nlinarith only [h₁,norm_nonneg (mean (X w) l)]
    have hdiv := pow_le_pow_left₀ hdisp (hD w) 3
    have htail := Mettapedia.ProbabilityTheory.FiniteExponentialSources.power_le_shifted_exp
      (mul_nonneg ha.le (selectedPotential_nonneg S w))
      (show 0 ≤ 32*h from mul_nonneg (by norm_num) hh) 3
    have htail' : (F w)^3 ≤ ((64*h)^3+48*Real.exp (a*F w-32*h))/a^3 := by
      apply (le_div_iff₀ (pow_pos ha 3)).mpr
      simp only [mul_pow] at htail
      norm_num at htail
      change (F w)^3*a^3 ≤ _
      linarith only [show a^3*(F w)^3 ≤ _ from htail]
    calc
      _ ≤ 4*(s+424)^2 * (1 - ‖mean (X w) l‖^2)^3 * J := hforce
      _ ≤ 4*(s+424)^2 * (F w / 2)^3 * J :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by positivity)) hJ
      _ = ((s+424)^2*J/2)*(F w)^3 := by ring
      _ ≤ ((s+424)^2*J/2)*(((64*h)^3+48*Real.exp (a*F w-32*h))/a^3) :=
        mul_le_mul_of_nonneg_left htail' (by positivity)
      _ = _ := by unfold K; ring
  simp_rw [hg]
  have hG₂ : Integrable (fun w => (G w)^2) μ :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun μ (hG.pow 2)
  have hExp : Integrable (fun w => Real.exp (a*F w-32*h)) μ :=
    CompactTransferGap.IntegralKernel.integrable_continuous_fun μ
      (((continuous_const.mul hF).sub continuous_const).rexp)
  refine (integral_mono hG₂ ((integrable_const _).add (hExp.const_mul 48) |>.const_mul K) hp).trans ?_
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (hExp.const_mul _), integral_const_mul,
    integral_const, probReal_univ, one_smul]
  calc
    _ ≤ K*((64*h)^3 + 48*1) := mul_le_mul_of_nonneg_left
      (add_le_add (le_refl ((64*h)^3)) (mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ) ≤ 48))) hK
    _ = _ := by unfold K J; ring

/-- Embed the coarsest eliminated root coordinates in the full history. -/
def coarsestRoots (n j : ℕ) : RootIndex n ↪ NoiseIndex n j where
  toFun := coarsestIndex n j
  inj' := by
    induction j with
    | zero => exact Function.injective_id
    | succ j ih => exact fun _ _ h => ih (Sum.inl.inj h)

theorem coarsest_fixedRoot_eq (n j : ℕ) (U : Field n) (w : NoiseConfig n j) :
    coarsestField n j (fixedRootMap n j U w) =
      rootedSection n U (fun i => w (coarsestRoots n j i)) := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih _

/-- The two actual adjacent kernel remainders have a small force moment
under the same full generated posterior at thermal curved retention and
thermal pins. The width and the local source constants precede volume. -/
theorem pinned_curved_two_layer_force_mean_sq (n j : ℕ) {α β uV uP : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (huV : 0 ≤ uV) (huP : 0 ≤ uP)
    (V : Field n) (hV : ∀ p, β * SU2WilsonAssembly.ScaleTwo.plaquetteAction p V ≤ uV)
    (P : Finset (NoiseIndex n (j+1))) (z : NoiseConfig n (j+1))
    (hpin : ∀ i∈P, β * potential (z i) ≤ uP)
    (b : Link 4 (doubleIndex n) → Vector) (hb : ∀ e,IsTree e → b e = 0)
    (c : Link 4 (doubleIndex (doubleIndex n)) → Vector) (hc : ∀ e,IsTree e → c e = 0) :
    let s := α*β
    let a := β*curvedNoiseSourceRate α (j+1)
    let H := max 0 (2*curvedShellBudget α (j+1) uV uP+1)
    let μ := pinnedLaw n (j+1) β α V P z
    let X (w : NoiseConfig n (j+1)) := coarsestField n (j+1) (fixedRootMap n (j+1) V w)
    let Y (w : NoiseConfig n (j+1)) := olderField n j (fixedRootMap n (j+1) V w)
    (∀ l : Link 4 n,
      (∫ w,(deriv (fun t => remainder s (mean (translateField (X w) b t) l)) 0)^2 ∂μ) ≤
        (s+424)^2 * rowSpeedMass (fun k => ‖b k‖) l * ((64*H)^3+48) / (2*a^3)) ∧
    (∀ e : Link 4 (doubleIndex n),
      (∫ w,(deriv (fun t => remainder s (mean (translateField (Y w) c t) e)) 0)^2 ∂μ) ≤
        (s+424)^2 * rowSpeedMass (fun k => ‖c k‖) e * ((64*H)^3+48) / (2*a^3)) := by
  intro s a H μ X Y
  let : IsProbabilityMeasure μ := pinnedLaw_probability n (j+1) β α V P z
  have ha : 0 < a := mul_pos hβ (curvedNoiseSourceRate_pos hα _)
  have hH : 0 ≤ H := le_max_left _ _
  have hs : 0 ≤ s := mul_nonneg hα.le hβ.le
  have hsource (S : Finset (NoiseIndex n (j+1))) :
      (∫ w,Real.exp (a*selectedPotential S w) ∂μ) ≤ Real.exp (H * S.card) :=
    (pinned_curved_local_exponential_moment hα (j+1) hβ huV huP n V hV P z hpin S).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  constructor
  · intro l
    simp_rw [X,coarsest_fixedRoot_eq]
    exact rooted_remainder_force_mean_sq_of_source μ (coarsestRoots n (j+1)) V b hb l hs ha hH hsource
  · intro e
    simp_rw [Y,olderField_fixedRootMap]
    exact rooted_remainder_force_mean_sq_of_source μ (olderIndex n j) (referenceLift V) c hc e hs ha hH hsource

end Mettapedia.QuantumTheory.YangMills.WilsonKernelForceRemainder
