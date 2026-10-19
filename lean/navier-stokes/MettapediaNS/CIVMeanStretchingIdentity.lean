import MettapediaNS.CIVLocalMeridional

/-!
# The genuine axisymmetric stretching identity on a meridian

The angular derivative of the same velocity supplies the matrix column
used in the cylindrical identity. The dangerous radial derivative of
axial velocity and the swirl interaction remain explicit. No sign of
either term is assumed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVMeanStretchingIdentity

open Set Filter Function MeasureTheory
open SwirlBudget AveragedSwirl CIVAngularMean CIVAngularCurl CIVAngularTensor
open EulerSmoothLimit
open scoped Topology ContDiff InnerProductSpace

private theorem angular_column_stretching (A : Space →L[ℝ] Space) (v : Space)
    {R : ℝ} (hR : R ≠ 0) (hc : R • A (e 1) = angular v) :
    let Ω := curlLinear A
    ⟪Ω, A Ω⟫_ℝ = (A (e 0)) 0 * (Ω 0) ^ 2 + (v 0 / R) * (Ω 1) ^ 2 +
      (A (e 2)) 2 * (Ω 2) ^ 2 +
      ((A (e 2)) 0 + (A (e 0)) 2) * (Ω 0) * (Ω 2) -
      2 * (v 1 / R) * (Ω 0) * (Ω 1) := by
  have hc0 : R * (A (e 1)) 0 = -v 1 := by
    simpa [angular, PiLp.smul_apply] using congrArg (fun y : Space => y 0) hc
  have hc1 : R * (A (e 1)) 1 = v 0 := by
    simpa [angular, PiLp.smul_apply] using congrArg (fun y : Space => y 1) hc
  have hc2 : R * (A (e 1)) 2 = 0 := by
    simpa [angular, PiLp.smul_apply] using congrArg (fun y : Space => y 2) hc
  have h0 : (A (e 1)) 0 = -v 1 / R := (eq_div_iff hR).mpr (by nlinarith)
  have h1 : (A (e 1)) 1 = v 0 / R := (eq_div_iff hR).mpr (by nlinarith)
  have h2 : (A (e 1)) 2 = 0 := (mul_eq_zero.mp hc2).resolve_left hR
  let Ω := curlLinear A
  have he : Ω = Ω 0 • e 0 + Ω 1 • e 1 + Ω 2 • e 2 := by
    ext i
    fin_cases i <;> simp [e_apply]
  have hA : A Ω = Ω 0 • A (e 0) + Ω 1 • A (e 1) + Ω 2 • A (e 2) := by
    conv_lhs => rw [he]
    simp only [map_add, map_smul]
  change ⟪Ω, A Ω⟫_ℝ = _
  rw [hA]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply,
    RCLike.inner_apply, conj_trivial, smul_eq_mul]
  simp only [Ω, curlLinear_apply, h0, h1, h2]
  simp
  ring

/-- Only the actual orbit and derivative at the point are needed;
the velocity need not be smooth outside its physical neighbourhood. -/
theorem meridian_stretching_identity (U : Space → Space) (R Z : ℝ) (hR : R ≠ 0)
    (hU : DifferentiableAt ℝ U !₂[R, 0, Z])
    (hrot : ∀ θ, U (rot θ !₂[R, 0, Z]) = rot θ (U !₂[R, 0, Z])) :
    let x : Space := !₂[R, 0, Z]
    let Ω := curlField U x
    ⟪Ω, fderiv ℝ U x Ω⟫_ℝ =
      (fderiv ℝ U x (e 0)) 0 * (Ω 0) ^ 2 + ((U x) 0 / R) * (Ω 1) ^ 2 +
      (fderiv ℝ U x (e 2)) 2 * (Ω 2) ^ 2 +
      ((fderiv ℝ U x (e 2)) 0 + (fderiv ℝ U x (e 0)) 2) * (Ω 0) * (Ω 2) -
      2 * ((U x) 1 / R) * (Ω 0) * (Ω 1) := by
  let x : Space := !₂[R, 0, Z]
  have hd : HasDerivAt (fun θ => U (rot θ x)) (fderiv ℝ U x (angular x)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0 hU.hasFDerivAt (hasDerivAt_rot_zero x) (rot_zero x).symm
  have he : (fun θ => U (rot θ x)) = fun θ => rot θ (U x) := funext hrot
  have ha : fderiv ℝ U x (angular x) = angular (U x) := by
    rw [he] at hd
    exact hd.unique (hasDerivAt_rot_zero (U x))
  have hx : angular x = R • e 1 := by
    ext i
    fin_cases i <;> simp [x, angular, e_apply]
  rw [hx, map_smul] at ha
  simpa only [curlLinear_fderiv] using angular_column_stretching (fderiv ℝ U x) (U x) hR ha

end Mettapedia.FluidDynamics.NavierStokes.CIVMeanStretchingIdentity
