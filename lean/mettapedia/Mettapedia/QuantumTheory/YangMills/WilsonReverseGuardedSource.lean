/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonHistoryHessianUpper

/-!
# The frozen spatial weight in short reverse histories

The actual fixed-reference log-Haar Hamiltonian retains a compressed
weighted Hessian reserve for up to four kernels at the frozen spatial rate.
The estimate uses the nonzero-disc bound for the reference denominator
along with the existing finite-range Hessian row. The retained field is
regular and the free directions read only the indicated regular collar.
-/

noncomputable section
set_option autoImplicit false
open Finset
open scoped Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonReverseGuardedSource

open StrongCouplingCrossing SU2WilsonAveragedBlock SU2WilsonAveragedFixedRoot
  SU2WilsonAveragedRegional SU2WilsonAveragedRootedHistory SU2WilsonCoordinates
  SU2WilsonBlockIntegration WilsonDyadicGeometry WilsonHistoryHessianUpper
  WilsonHistoryLocalConfinement WilsonWeightedHistoryHessian
open SU2WilsonAveragedHaarHistory (HistoryTangent)
open SU2WilsonAveragedResolvent (origin)
open SU2WilsonAveragedSmallFieldHessian (fixedLogHamiltonian)
open WilsonCurrentScoreForcing (mask mask_apply)
open Mettapedia.ProbabilityTheory.LocalConvexity (mass scale)
open Mettapedia.Analysis
open WilsonKineticReference (factorDecayRate factorRadius wilsonReserve)
open WilsonGaussianSourceLocality (frozenSpatialRate frozenSpatialRate_pos)
open SU2WilsonAveragedConditionalLocality (conditionalInverseRate)
open SU2WilsonAveragedGaussianAnalytic (precisionRadius referenceRadius diagonalRadius
  diagonalMajorant gaugeMajorant regularMajorant)

private theorem referenceRadius_le_millionth : referenceRadius ≤ 1 / (10 : ℝ)^6 := by
  have h₁ := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 5/4)
  have h₂ := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1/4)
  have h₃ : (1 : ℝ) ≤ (Real.exp (1/4))^10 := one_le_pow₀ h₂
  have hB : (32 : ℝ) ≤ diagonalMajorant := by
    unfold diagonalMajorant regularMajorant
    linarith only [h₁, h₂, h₃]
  refine (min_le_right _ _ : referenceRadius ≤ diagonalRadius).trans ?_
  unfold diagonalRadius HolomorphicDiskBounds.nonzeroRadius
  refine (min_le_right _ _).trans ?_
  apply (div_le_iff₀ (by linarith only [hB] : (0 : ℝ) < 8 * diagonalMajorant)).mpr
  linarith only [hB]

private theorem factorDecayRate_upper : factorDecayRate ≤ 1 / (10 : ℝ)^34 := by
  have hexp := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 5/4)
  have hG : (10 : ℝ)^10 ≤ gaugeMajorant := by
    unfold gaugeMajorant regularMajorant
    linarith only [hexp, Real.exp_pos (1/4 : ℝ)]
  have hP : precisionRadius ≤ 1 / (10 : ℝ)^19 := by
    unfold precisionRadius HolomorphicDiskBounds.nonzeroRadius
    refine (min_le_right _ _).trans ?_
    apply (div_le_iff₀ (by linarith only [hG] : (0 : ℝ) < 8 * gaugeMajorant)).mpr
    linarith only [hG, referenceRadius_le_millionth]
  have hf : factorRadius ≤ 4 / (10 : ℝ)^34 := by
    unfold factorRadius PositiveFourierFactor.radius HolomorphicDiskBounds.nonzeroRadius
    refine (min_le_right _ _).trans ?_
    unfold wilsonReserve
    linarith only [hP]
  unfold factorDecayRate
  apply (div_le_iff₀ (by positivity [Real.pi_pos])).mpr
  linarith only [hf, Real.two_le_pi]

/-- A numerical lower bound on the unchanged curved-chart stiffness for
all histories through four normalized kernels. -/
theorem curvedHessianRate_lower (j : ℕ) (hj : j ≤ 3) :
    1 / (10 : ℝ)^26 ≤ curvedHessianRate 4 j := by
  have hF : confinementFactor 4 j ≤ (10 : ℝ)^25 := by
    interval_cases j <;> norm_num [confinementFactor, parentCurvatureFactor]
  have hFpos := confinementFactor_pos (by norm_num : (0 : ℝ) < 4) j
  have hp := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
  have hden : Real.pi^2 * confinementFactor 4 j ≤ 16 * (10 : ℝ)^25 :=
    mul_le_mul (by simpa only [show (4 : ℝ)^2 = 16 by norm_num] using hp) hF
      hFpos.le (by norm_num)
  unfold curvedHessianRate
  apply (le_div_iff₀ (by positivity [Real.pi_pos])).mpr
  linarith only [hden]

private theorem frozen_rate_small : 32 * frozenSpatialRate ≤ (1 / (10 : ℝ)^34) / 32 := by
  have h := min_le_left factorDecayRate conditionalInverseRate
  unfold frozenSpatialRate
  linarith only [h, factorDecayRate_upper]

/-- The compressed regular-collar Hessian on a fixed next retained field.
Coordinates outside the collar can take any values in the principal chart. -/
theorem fixedLogHamiltonian_frozen_gap (n j : ℕ) (hj : j ≤ 3) {β : ℝ}
    (hβ : 1 ≤ β)
    (hthermal : 4 * (4194304 + 64 * Real.exp 2) / curvedHessianRate 4 j ≤ β)
    (V : Field n) (D : Finset (NoiseIndex n j)) (B A : HistoryTangent n j)
    (hA : ∀ i ∉ D, A i = 0) (hB : ∀ i, ‖B i‖ < Real.pi)
    (hguard : ∀ i ∈ collar n j D, ‖B i‖ ≤ curvedRegularRadius 4 j)
    (hV : ∀ p : Plaquette 4 n,
      ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤ curvedHessianRate 4 j / 1728)
    (f : Link 4 n → ℝ) (hf : ∀ i l, |f i - f l| ≤ 32 * frozenSpatialRate * dist i l) :
    let w (i : NoiseIndex n j) := Real.exp (f (origin n j i))
    (β * curvedHessianRate 4 j / 4) * mass (scale w A) ≤
      fderiv ℝ (fderiv ℝ (fixedLogHamiltonian n j β 4 V)) B A
        (scale (fun i => (w i)^2) A) := by
  intro w
  let C := mask (collar n j D) B
  have hC (i : NoiseIndex n j) : ‖C i‖ ≤ curvedRegularRadius 4 j := by
    by_cases hi : i ∈ collar n j D
    · simpa only [C, mask_apply, hi, ite_true] using hguard i hi
    · simp only [C, mask_apply, hi, ite_false, norm_zero]
      exact (curvedRegularRadius_pos (by norm_num) j).le
  have hc (i : NoiseIndex n j) : ‖C i‖ < Real.pi :=
    (hC i).trans_lt ((curvedRegularRadius_le 4 j).trans_lt (by linarith [Real.two_le_pi]))
  rw [fixedLogHamiltonian_hessian_eq_of_collar n j β 4 V D B C A
    (scale (fun i => (w i)^2) A) hB hc (fun i hi => by simp [C, mask_apply, hi])
    hA (fun i hi => by simp [scale, hA i hi])]
  have hsmall := frozen_rate_small
  refine fixedLogHamiltonian_weighted_gap_log (a := 32 * frozenSpatialRate) (by norm_num)
    (by norm_num) n j hβ hthermal V C A hC hV
    (by positivity [frozenSpatialRate_pos]) (hsmall.trans (by norm_num)) ?_ f hf
  exact (show 32 * (32 * frozenSpatialRate) * secondRowBudget ≤ 1 / (10 : ℝ)^26 by
    unfold secondRowBudget
    linarith only [hsmall]).trans (curvedHessianRate_lower j hj)

end Mettapedia.QuantumTheory.YangMills.WilsonReverseGuardedSource
