import MettapediaNS.CIVCutoffDivCurl

/-!
# Cutoff recovery of the genuine second spatial derivative

Curl and divergence are commuted with actual coordinate derivatives.
Solenoidality is retained on an open neighbourhood of the cutoff support.
No terminal bound on the cutoff remainder is part of this spatial estimate.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVSecondDivCurl

open Set Filter MeasureTheory
open _root_.NavierStokes.ProblemStatement (coordinateVector)
open SwirlBudget CIVAngularCurl CIVAngularTensor CIVCutoffDivCurl
open EulerSmoothLimit EulerVectorCalculus EulerMeanHarmonic EulerMeanVectorIdentities
open scoped Topology ContDiff InnerProductSpace

/-- Frobenius energy of the original velocity Hessian in the physical basis. -/
def hessianSq (V : Space → Space) (x : Space) : ℝ :=
  ∑ i : Fin 3, derivativeSq (vectorPartial V i) x

/-- Differentiating a true coordinate derivative retains the symmetric Hessian. -/
theorem fderiv_vectorPartial (V : Space → Space) (hV : ContDiff ℝ ∞ V)
    (i : Fin 3) (x : Space) :
    fderiv ℝ (vectorPartial V i) x = fderiv ℝ (fderiv ℝ V) x (e i) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ V) x :=
    ((hV.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt
  have hs : IsSymmSndFDerivAt ℝ V x := hV.contDiffAt.isSymmSndFDerivAt (n := ∞) (by simp)
  apply ContinuousLinearMap.ext
  intro y
  unfold vectorPartial
  rw [fderiv_clm_apply hD (differentiableAt_const _)]
  simpa [e, coordinateVector] using hs.eq y (e i)

/-- The curl of a coordinate derivative is the same coordinate derivative of curl. -/
theorem curlField_vectorPartial (V : Space → Space) (hV : ContDiff ℝ ∞ V)
    (i : Fin 3) (x : Space) :
    curlField (vectorPartial V i) x = vectorPartial (curlField V) i x := by
  have hD : DifferentiableAt ℝ (fderiv ℝ V) x :=
    ((hV.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt
  have he : curlField V = fun y => curlLinear (fderiv ℝ V y) :=
    funext fun y => (curlLinear_fderiv V y).symm
  rw [← curlLinear_fderiv, fderiv_vectorPartial V hV, he]
  unfold vectorPartial
  have hdC : fderiv ℝ (fun y => curlLinear (fderiv ℝ V y)) x =
      curlLinear.comp (fderiv ℝ (fderiv ℝ V) x) := by
    simpa only [Function.comp_def] using (curlLinear.hasFDerivAt.comp x hD.hasFDerivAt).fderiv
  rw [hdC]
  rfl

/-- Divergence commutes with the genuine coordinate derivative. -/
theorem divergence_vectorPartial (V : Space → Space) (hV : ContDiff ℝ ∞ V)
    (i : Fin 3) (x : Space) :
    divergence (vectorPartial V i) x = partialDerivative (divergence V) i x := by
  have hc (j : Fin 3) : ContDiff ℝ ∞ (fun y => V y j) := (contDiff_piLp 2).mp hV j
  have he (j : Fin 3) : (fun y => vectorPartial V i y j) =
      partialDerivative (fun y => V y j) i := funext fun y => vectorPartial_apply V hV i j y
  rw [divergence_coordinate_sum _ (vectorPartial_smooth V hV i),
    divergence_coordinate_sum V hV,
    partialDerivative_sum _ (fun j => contDiff_partialDerivative _ (hc j) j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [he]
  exact partialDerivative_comm _ ((hc j).of_le (by simp)) i j x

/-- The same universal coefficients recover the true Hessian. The open
neighbourhood supplies the derivative of divergence zero at the support. -/
theorem weighted_hessianSq_le (χ : Space → ℝ) (V : Space → Space)
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) (hV : ContDiff ℝ ∞ V)
    {O : Set Space} (hO : IsOpen O) (hχO : tsupport χ ⊆ O)
    (hd : ∀ x ∈ O, divergence V x = 0) :
    (∫ x, χ x ^ 2 * hessianSq V x) ≤
      4 * (∫ x, χ x ^ 2 * derivativeSq (curlField V) x) +
        8 * ∫ x, ‖gradient χ x‖ ^ 2 * derivativeSq V x := by
  have hvp (i : Fin 3) := vectorPartial_smooth V hV i
  have hvpd (i : Fin 3) (x : Space) (hx : x ∈ tsupport χ) :
      divergence (vectorPartial V i) x = 0 := by
    rw [divergence_vectorPartial V hV i x]
    have he : divergence V =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hO.mem_nhds (hχO hx)] with y hy
      exact hd y hy
    unfold partialDerivative
    rw [he.fderiv_eq]
    simp
  have hAi (i : Fin 3) : Integrable (fun x => χ x ^ 2 * derivativeSq (vectorPartial V i) x) :=
    weighted_integrable hχ.continuous hcχ
      (continuous_derivativeSq ((hvp i).of_le (by simp)))
  have hCi (i : Fin 3) : Integrable (fun x => χ x ^ 2 * ‖curlField (vectorPartial V i) x‖ ^ 2) :=
    weighted_integrable hχ.continuous hcχ
      ((continuous_curlField ((hvp i).of_le (by simp))).norm.pow 2)
  have hRi (i : Fin 3) : Integrable (fun x => ‖gradient χ x‖ ^ 2 * ‖vectorPartial V i x‖ ^ 2) :=
    remainder_integrable hχ hcχ (hvp i).continuous
  have hC : (∑ i : Fin 3, ∫ x, χ x ^ 2 * ‖curlField (vectorPartial V i) x‖ ^ 2) =
      ∫ x, χ x ^ 2 * derivativeSq (curlField V) x := by
    rw [← integral_finsetSum _ (fun i _ => hCi i)]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [curlField_vectorPartial V hV, derivativeSq, vectorPartial,
      e, coordinateVector, Finset.mul_sum]
  have hR : (∑ i : Fin 3, ∫ x, ‖gradient χ x‖ ^ 2 * ‖vectorPartial V i x‖ ^ 2) =
      ∫ x, ‖gradient χ x‖ ^ 2 * derivativeSq V x := by
    rw [← integral_finsetSum _ (fun i _ => hRi i)]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [derivativeSq, vectorPartial, e, coordinateVector, Finset.mul_sum]
  calc
    _ = ∑ i : Fin 3, ∫ x, χ x ^ 2 * derivativeSq (vectorPartial V i) x := by
      simp only [hessianSq, Finset.mul_sum]
      exact integral_finsetSum _ (fun i _ => hAi i)
    _ ≤ ∑ i : Fin 3, (4 * (∫ x, χ x ^ 2 * ‖curlField (vectorPartial V i) x‖ ^ 2) +
        8 * ∫ x, ‖gradient χ x‖ ^ 2 * ‖vectorPartial V i x‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      exact weighted_derivativeSq_le χ (vectorPartial V i) hχ hcχ (hvp i) (hvpd i)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hC, hR]

end Mettapedia.FluidDynamics.NavierStokes.CIVSecondDivCurl
