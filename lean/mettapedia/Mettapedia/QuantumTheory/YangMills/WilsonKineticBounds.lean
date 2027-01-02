/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.Analysis.DyadicRootAveragingBounds
import Mettapedia.QuantumTheory.YangMills.WilsonKineticCurvature

/-!
# Coupled denominator bounds for the actual Wilson Gaussian reference

The principal dyadic filters have squared magnitude at least two fifths.
Keeping the diagonal and gauge denominators coupled through their common
scaled Laplacian then bounds every actual curvature coefficient by
`78125/128`, uniformly in volume, positive finite depth and compatible
unit Cartan phases. The same constant bounds the complete pole-cleared
curvature form, including zero covariant gradient.

This sharpens Gaussian reference data. It does not identify a nonlinear
generated action or supply that action's conditional Hessian gap, normalized
source ratio or bad-region payment.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Finset
open scoped Classical Matrix ComplexOrder
namespace Mettapedia.QuantumTheory.YangMills.WilsonKineticBounds
open StrongCouplingCrossing WilsonDyadicGeometry WilsonMaxwellBlock
open SU2WilsonAveragedFourier SU2WilsonAveragedAlias
open SU2WilsonAveragedGaussianPrecision WilsonKineticCurvature

lemma principalMean_sq_lower (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀ k μ,‖u k μ‖=1) (hu : ∀ k μ,(u (k+1) μ)^2=u k μ)
    (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ : Fin 4) :
    (2/5:ℝ)≤‖principalMean n u J ψ μ‖^2 :=
  Mettapedia.Analysis.DyadicRootAveraging.filter_sq_lower_two_fifths J _
    (fun k=>principalPhase_norm n u hunit k ψ μ)
    (fun k=>principalPhase_square n u hu k ψ μ)
    (fun k=>principalPhase_re n u k ψ μ)

lemma cellFilter_lower (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀ k μ,‖u k μ‖=1) (hu : ∀ k μ,(u (k+1) μ)^2=u k μ)
    (J : ℕ) (ψ : AddChar (Site 4 n) ℂ) : (16/625:ℝ)≤cellFilter n u J ψ := by
  have h := prod_le_prod₀ (s:=(univ : Finset (Fin 4)))
    (show ∀ i∈(univ : Finset (Fin 4)),(0:ℝ)≤2/5 by intros;norm_num)
    (fun i _=>principalMean_sq_lower n u hunit hu J ψ i)
  norm_num only [prod_const,card_univ,Fintype.card_fin] at h
  exact h

/-- Keep the diagonal and gauge denominators coupled through their common
 kinetic parameter; independent worst bounds lose this cancellation. -/
theorem coefficient_upper (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀ k μ,‖u k μ‖=1) (hu : ∀ k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (μ ν : Fin 4) :
    coefficient n u j ψ μ ν≤(78125/128:ℝ) := by
  let c := cellFilter n u (j+1) ψ
  let r := scaledLaplacian n u (j+1) ψ
  let E := fun κ=>‖scaledGradient n u (j+1) ψ κ‖^2
  let F := fun κ=>‖principalMean n u (j+1) ψ κ‖^2
  let h := clearedDiagonal n u j ψ
  let a := clearedGaugeFactor n u j ψ
  have hc : (16/625:ℝ)≤c := cellFilter_lower n u hunit hu (j+1) ψ
  have hc0 : 0<c := lt_of_lt_of_le (by norm_num) hc
  have hr0 : 0≤r := (scaledLaplacian_bounds n u hunit hu (j+1) ψ).1
  have ha0 : 0<a := lt_of_lt_of_le (by norm_num) (clearedGaugeFactor_bounds n u hunit hu j ψ).1
  have hh0 (κ : Fin 4) : 0<h κ := lt_of_lt_of_le (by norm_num) (clearedDiagonal_bounds n u hunit hu j ψ κ).1
  have hFlo (κ : Fin 4) : (2/5:ℝ)≤F κ := principalMean_sq_lower n u hunit hu (j+1) ψ κ
  have hFup (κ : Fin 4) : F κ≤1 := (principalMean_sq_bounds n u hunit hu (j+1) ψ κ).2
  have hhlow (κ : Fin 4) : c*(2/5)+r/4≤h κ := by
    have h1 := mul_le_mul_of_nonneg_left (hFlo κ) hc0.le
    have h2 := mul_le_mul_of_nonneg_left (regularPart_bounds n u hunit hu j ψ κ).1 hr0
    dsimp only [h,clearedDiagonal]
    change c*(2/5)+r/4≤c*F κ+r*regularPart n u j ψ κ
    nlinarith only [h1,h2]
  have hhup (κ : Fin 4) : h κ≤c+r/2 := by
    have h1 := mul_le_mul_of_nonneg_left (hFup κ) hc0.le
    have h2 := mul_le_mul_of_nonneg_left (regularPart_bounds n u hunit hu j ψ κ).2 hr0
    change c*F κ+r*regularPart n u j ψ κ≤c+r/2
    nlinarith only [h1,h2]
  have hs0 : 0<c+r/2 := by linarith
  have ha : (2/5:ℝ)≤a*(c+r/2) := by
    by_cases hr : r=0
    · have he (κ : Fin 4) : E κ=0 := by
        have h := single_le_sum (fun κ (_ : κ∈(univ : Finset (Fin 4)))=>sq_nonneg ‖scaledGradient n u (j+1) ψ κ‖) (mem_univ κ)
        change E κ≤r at h
        rw [hr] at h
        exact le_antisymm h (sq_nonneg _)
      have hae : a=1/c := by
        change (1-∑ κ : Fin 4,E κ*regularPart n u j ψ κ/h κ)/c=1/c
        simp only [he,zero_mul,zero_div,sum_const_zero,sub_zero]
      rw [hr,zero_div,add_zero,hae,one_div,inv_mul_cancel₀ hc0.ne']
      norm_num
    · have hrp : 0<r := lt_of_le_of_ne hr0 (Ne.symm hr)
      have hp (κ : Fin 4) : (2/5:ℝ)/(c+r/2)≤F κ/h κ := by
        apply (div_le_div_iff₀ hs0 (hh0 κ)).mpr
        have h1 := mul_le_mul_of_nonneg_left (hhup κ) (show (0:ℝ)≤2/5 by norm_num)
        have h2 := mul_le_mul_of_nonneg_right (hFlo κ) hs0.le
        exact h1.trans h2
      have hpE (κ : Fin 4) := mul_le_mul_of_nonneg_left (hp κ) (sq_nonneg ‖scaledGradient n u (j+1) ψ κ‖)
      have hsum : r*((2/5)/(c+r/2))≤∑ κ : Fin 4,E κ*F κ/h κ := by
        change (∑ κ : Fin 4,E κ)*((2/5)/(c+r/2))≤_
        rw [sum_mul]
        apply sum_le_sum
        intro κ _
        convert hpE κ using 1;ring
      rw [←clearedGaugeFactor_identity n u hunit hu j ψ] at hsum
      change r*((2/5)/(c+r/2))≤r*a at hsum
      have ha' : (2/5:ℝ)/(c+r/2)≤a := (mul_le_mul_iff_right₀ hrp).mp hsum
      exact (div_le_iff₀ hs0).mp ha'
  let b := c*(2/5)+r/4
  have hb0 : 0≤b := by dsimp [b];positivity
  have hb : c*(4/25)*(c+r/2)≤b^2 := by
    dsimp only [b]
    nlinarith [mul_nonneg hc0.le hr0,sq_nonneg r]
  have hp1 : b^2≤h μ*h ν := by
    simpa only [pow_two] using mul_le_mul (hhlow μ) (hhlow ν) hb0 (hh0 μ).le
  have hp2 : c*(8/125)*(c+r/2)≤b^2*(2/5) := by nlinarith only [hb]
  have hp3 := mul_le_mul_of_nonneg_left ha (sq_nonneg b)
  have hp4 : c*(8/125)≤b^2*a := by nlinarith only [hp2,hp3,hs0]
  have hp5 := mul_le_mul_of_nonneg_right hp1 ha0.le
  have hp : (128/78125:ℝ)≤h μ*h ν*a := by nlinarith only [hc,hp4,hp5]
  have hi := inv_anti₀ (by norm_num : (0:ℝ)<128/78125) hp
  norm_num at hi
  simpa only [coefficient,mul_inv_rev,h,a] using hi

/-- The improved coefficient bounds the actual repeated Gaussian
 curvature form, including zero covariant gradient and harmonic modes. -/
theorem clearedPrecision_curvature_upper (n : ℕ) (u : ℕ → Fin 4 → ℂ)
    (hunit : ∀ k μ,‖u k μ‖=1) (hu : ∀ k μ,(u (k+1) μ)^2=u k μ)
    (j : ℕ) (ψ : AddChar (Site 4 n) ℂ) (A : Fin 4 → ℂ) :
    (star A ⬝ᵥ (clearedPrecision n u j ψ *ᵥ A)).re≤
      (78125/128:ℝ)*curlEnergy
        (SU2WilsonAveragedGaugeCoordinates.modeGradient (fun κ=>(u 0 κ)^2) ψ) A := by
  rw [clearedPrecision_eq_curvatureSymbol n u hunit hu,
    curvatureSymbol_quadratic _ _ _ (coefficient_symm n u j ψ)]
  have h := sum_le_sum (s:=univ) (fun μ _=>sum_le_sum (s:=univ)
    (fun ν _=>mul_le_mul_of_nonneg_right (coefficient_upper n u hunit hu j ψ μ ν)
      (sq_nonneg ‖SU2WilsonAveragedGaugeCoordinates.modeGradient (fun κ=>(u 0 κ)^2) ψ μ*A ν-
        SU2WilsonAveragedGaugeCoordinates.modeGradient (fun κ=>(u 0 κ)^2) ψ ν*A μ‖)))
  simp only [←mul_sum] at h
  dsimp only [WilsonKineticCurvature.curlEnergy]
  linarith

end Mettapedia.QuantumTheory.YangMills.WilsonKineticBounds
