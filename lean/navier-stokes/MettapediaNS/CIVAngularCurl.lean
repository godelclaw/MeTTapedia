import MettapediaNS.CIVAngularMean
import Mettapedia.FluidDynamics.NavierStokes.StochasticLagrangian.VorticityStretchingGate

/-!
# Curl of the actual co-rotating angular mean

Curl transforms as a vector under the same proper rotation as the
velocity. The derivative matrix must be conjugated on both sides; a
fixed coordinate derivative does not commute with the vector mean.
The resulting identities retain the vorticity of the actual fluctuation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVAngularCurl

open Set Filter Function MeasureTheory
open _root_.NavierStokes.ProblemStatement
open SwirlBudget AveragedSwirl CirculationFlux CIVAngularMean
open scoped Topology ContDiff

/-- The antisymmetric part of a genuine spatial derivative matrix. -/
def curlLinear : (Space →L[ℝ] Space) →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => !₂[(A (e 1)) 2 - (A (e 2)) 1,
        (A (e 2)) 0 - (A (e 0)) 2, (A (e 0)) 1 - (A (e 1)) 0]
      map_add' := by
        intro A B
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := by
        intro c A
        ext i
        fin_cases i <;> simp <;> ring }

@[simp] theorem curlLinear_apply (A : Space →L[ℝ] Space) :
    curlLinear A = !₂[(A (e 1)) 2 - (A (e 2)) 1,
      (A (e 2)) 0 - (A (e 0)) 2, (A (e 0)) 1 - (A (e 1)) 0] := rfl

/-- This is the existing Cartesian curl, rather than a new vorticity. -/
theorem curlLinear_fderiv (U : Space → Space) (x : Space) :
    curlLinear (fderiv ℝ U x) = curlField U x := by
  ext i
  fin_cases i <;> simp [curlLinear, curlField, e, coordinateVector]

/-- Both derivative indices rotate before taking the antisymmetric part. -/
theorem curlLinear_conjugate (A : Space →L[ℝ] Space) (θ : ℝ) :
    curlLinear ((rotCLM (-θ)).comp (A.comp (rotCLM θ))) =
      rot (-θ) (curlLinear A) := by
  have h0 : rot θ (e 0) = Real.cos θ • e 0 + Real.sin θ • e 1 := rot_e0 θ
  have h1 : rot θ (e 1) = -Real.sin θ • e 0 + Real.cos θ • e 1 := rot_e1 θ
  have h2 : rot θ (e 2) = e 2 := rot_e2 θ
  simp only [curlLinear_apply, ContinuousLinearMap.comp_apply, rotCLM_apply]
  rw [h0, h1, h2]
  simp only [map_add, map_smul]
  ext i
  fin_cases i <;> simp [rot]
  · ring
  · ring
  · linear_combination ((A (e 0)) 1 - (A (e 1)) 0) * Real.sin_sq_add_cos_sq θ

/-- Curl commutes with the actual co-rotating mean. -/
theorem curlField_meanVel {U : Space → Space} (hU : ContDiff ℝ 1 U) (x : Space) :
    curlField (meanVel U) x = meanVel (curlField U) x := by
  have hc : Continuous (fun θ : ℝ =>
      (rotCLM (-θ)).comp ((fderiv ℝ U (rot θ x)).comp (rotCLM θ))) := by
    apply continuous_clm_apply.mpr
    intro a
    have hDU := hU.continuous_fderiv (by norm_num)
    simp only [ContinuousLinearMap.comp_apply, rotCLM_apply]
    fun_prop
  rw [← curlLinear_fderiv, (hasFDerivAt_meanVel hU x).fderiv, map_smul,
    ← ContinuousLinearMap.intervalIntegral_comp_comm curlLinear (hc.intervalIntegrable _ _)]
  simp only [curlLinear_conjugate, curlLinear_fderiv, meanVel]

theorem continuous_curlField {U : Space → Space} (hU : ContDiff ℝ 1 U) :
    Continuous (curlField U) := by
  have he : curlField U = fun x => curlLinear (fderiv ℝ U x) :=
    funext fun x => (curlLinear_fderiv U x).symm
  rw [he]
  exact curlLinear.continuous.comp (hU.continuous_fderiv (by norm_num))

theorem curlField_sub {U V : Space → Space} {x : Space}
    (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x) :
    curlField (fun y => U y - V y) x = curlField U x - curlField V x := by
  simp only [← curlLinear_fderiv, fderiv_fun_sub hU hV, map_sub]

/-- The mean vorticity transforms as a physical vector, including on the axis. -/
theorem curlField_meanVel_rot {U : Space → Space} (hU : ContDiff ℝ 1 U)
    (θ : ℝ) (x : Space) :
    curlField (meanVel U) (rot θ x) = rot θ (curlField (meanVel U) x) := by
  rw [curlField_meanVel hU, curlField_meanVel hU]
  exact meanVel_rot (continuous_curlField hU) θ x

/-- The vorticity of the actual fluctuation has zero vector angular mean. -/
theorem meanVel_curlField_fluctuation {U : Space → Space} (hU : ContDiff ℝ 1 U) (x : Space) :
    meanVel (curlField (fun y => U y - meanVel U y)) x = 0 := by
  have hm := contDiff_meanVel hU
  have he : curlField (fun y => U y - meanVel U y) =
      fun y => curlField U y - meanVel (curlField U) y := by
    funext y
    rw [curlField_sub (hU.differentiable (by norm_num) y)
      (hm.differentiable (by norm_num) y), curlField_meanVel hU]
  rw [he]
  exact meanVel_fluctuation (continuous_curlField hU) x

end Mettapedia.FluidDynamics.NavierStokes.CIVAngularCurl
