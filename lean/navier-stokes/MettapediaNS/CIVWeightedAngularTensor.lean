import MettapediaNS.CIVAngularTensor

/-!
# Weighted physical derivative energy of mean and fluctuation

The full derivative tensor is projected with both indices rotating.
Its exact angular orthogonality passes to physical ball integrals.
The coefficient is one for every continuous invariant cutoff.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVWeightedAngularTensor

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open SwirlBudget AveragedSwirl CirculationFlux CIVAngularMean CIVAngularCurl
open CIVAngularStretching CIVAngularIntegral CIVAngularTensor
open scoped Topology ContDiff InnerProductSpace

theorem derivativeSq_nonneg (U : Space → Space) (x : Space) : 0 ≤ derivativeSq U x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Mean and fluctuation split the original weighted derivative energy. -/
theorem weighted_derivativeSq_split {U : Space → Space} (hU : ContDiff ℝ 1 U)
    {χ : Space → ℝ} (hχc : Continuous χ) (hχ : ∀ θ y, χ (rot θ y) = χ y) (R : ℝ) :
    (∫ x in closedBall (0 : Space) R, χ x ^ 2 * derivativeSq U x) =
      (∫ x in closedBall (0 : Space) R, χ x ^ 2 * derivativeSq (meanVel U) x) +
        ∫ x in closedBall (0 : Space) R,
          χ x ^ 2 * derivativeSq (fun y => U y - meanVel U y) x := by
  have hv := contDiff_meanVel hU
  have hw := hU.sub hv
  have hχ2 : ∀ θ y, χ (rot θ y) ^ 2 = χ y ^ 2 := fun θ y => congrArg (· ^ 2) (hχ θ y)
  have hf : Continuous (fun x => χ x ^ 2 * derivativeSq U x) :=
    (hχc.pow 2).mul (continuous_derivativeSq hU)
  have hfc : Continuous (fun x => χ x ^ 2 * derivativeSq (meanVel U) x) :=
    (hχc.pow 2).mul (continuous_derivativeSq hv)
  have hwc : Continuous (fun x => χ x ^ 2 * derivativeSq (fun y => U y - meanVel U y) x) :=
    (hχc.pow 2).mul (continuous_derivativeSq hw)
  have hR := isCompact_closedBall (0 : Space) R
  calc
    _ = ∫ x in closedBall (0 : Space) R,
        scalarMean (fun y => χ y ^ 2 * derivativeSq U y) x :=
      (integral_scalarMean_closedBall hf R).symm
    _ = ∫ x in closedBall (0 : Space) R,
        (χ x ^ 2 * derivativeSq (meanVel U) x +
          scalarMean (fun y => χ y ^ 2 * derivativeSq (fun z => U z - meanVel U z) y) x) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [scalarMean_mul_invariant (fun y => χ y ^ 2) _ hχ2,
        scalarMean_mul_invariant (fun y => χ y ^ 2) _ hχ2,
        scalarMean_derivativeSq_split hU]
      ring
    _ = _ := by
      rw [integral_add (hfc.continuousOn.integrableOn_compact hR)
        ((continuous_scalarMean hwc).continuousOn.integrableOn_compact hR),
        integral_scalarMean_closedBall hwc R]

/-- Both tensors contract the same weighted derivative energy with
principal coefficient one, independently of the invariant cutoff. -/
theorem weighted_derivativeSq_contractions {U : Space → Space} (hU : ContDiff ℝ 1 U)
    {χ : Space → ℝ} (hχc : Continuous χ) (hχ : ∀ θ y, χ (rot θ y) = χ y) (R : ℝ) :
    (∫ x in closedBall (0 : Space) R, χ x ^ 2 * derivativeSq (meanVel U) x) ≤
      (∫ x in closedBall (0 : Space) R, χ x ^ 2 * derivativeSq U x) ∧
      (∫ x in closedBall (0 : Space) R,
        χ x ^ 2 * derivativeSq (fun y => U y - meanVel U y) x) ≤
        ∫ x in closedBall (0 : Space) R, χ x ^ 2 * derivativeSq U x := by
  have hh := weighted_derivativeSq_split hU hχc hχ R
  have hv : 0 ≤ ∫ x in closedBall (0 : Space) R, χ x ^ 2 * derivativeSq (meanVel U) x :=
    integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (derivativeSq_nonneg _ x))
  have hw : 0 ≤ ∫ x in closedBall (0 : Space) R,
      χ x ^ 2 * derivativeSq (fun y => U y - meanVel U y) x :=
    integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (derivativeSq_nonneg _ x))
  constructor <;> linarith

/-- One extra spatial derivative makes the actual vorticity C1. -/
theorem curlField_contDiff_one {U : Space → Space} (hU : ContDiff ℝ 2 U) :
    ContDiff ℝ 1 (curlField U) := by
  have he : curlField U = fun x => curlLinear (fderiv ℝ U x) :=
    funext (fun x => (curlLinear_fderiv U x).symm)
  rw [he]
  exact curlLinear.contDiff.comp (hU.fderiv_right (m := 1) (by norm_num))

/-- This is the derivative energy of the genuine mean and fluctuation
VORTICITIES of the original velocity, with no independent tensor input. -/
theorem weighted_vorticityGradient_contractions {U : Space → Space} (hU : ContDiff ℝ 2 U)
    {χ : Space → ℝ} (hχc : Continuous χ) (hχ : ∀ θ y, χ (rot θ y) = χ y) (R : ℝ) :
    (∫ x in closedBall (0 : Space) R, χ x ^ 2 * derivativeSq (curlField (meanVel U)) x) ≤
      (∫ x in closedBall (0 : Space) R, χ x ^ 2 * derivativeSq (curlField U) x) ∧
      (∫ x in closedBall (0 : Space) R,
        χ x ^ 2 * derivativeSq (curlField (fun y => U y - meanVel U y)) x) ≤
        ∫ x in closedBall (0 : Space) R, χ x ^ 2 * derivativeSq (curlField U) x := by
  have hU1 : ContDiff ℝ 1 U := hU.of_le (by norm_num)
  have hv := contDiff_meanVel hU1
  have he : curlField (meanVel U) = meanVel (curlField U) :=
    funext (curlField_meanVel hU1)
  have hw : curlField (fun y => U y - meanVel U y) =
      fun y => curlField U y - meanVel (curlField U) y := by
    funext x
    rw [curlField_sub (hU1.differentiable (by norm_num) x)
      (hv.differentiable (by norm_num) x), curlField_meanVel hU1]
  rw [he, hw]
  exact weighted_derivativeSq_contractions (curlField_contDiff_one hU) hχc hχ R

end Mettapedia.FluidDynamics.NavierStokes.CIVWeightedAngularTensor
