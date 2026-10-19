import MettapediaNS.CIVAxialCurl

/-!
# The same swirl pays the mixed-stretching pairings

The axial-component curl is azimuthal. This is proved for the actual
Cartesian field, including on the axis. Its true axial derivative has
the same geometry, so the two bulk terms produced by integration by
parts retain only the swirl of that same velocity.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVMixedSwirlPairing

open Set Filter Function MeasureTheory
open _root_.NavierStokes.ProblemStatement (SpaceTime)
open SwirlBudget AveragedSwirl CIVAngularMean CIVAngularCurl CIVAngularTensor
open CIVAngularStretching CIVMeridionalReflection CIVAxialCurl
open EulerSmoothLimit EulerMeanVectorIdentities
open scoped Topology ContDiff InnerProductSpace

private theorem axialCurl_first_zero (V : Space → Space) (hV : ContDiff ℝ ∞ V)
    (hrot : ∀ θ x, V (rot θ x) = rot θ (V x)) (R Z : ℝ) :
    (axialCurl V !₂[R, 0, Z]) 0 = 0 := by
  change (fderiv ℝ V !₂[R, 0, Z] (e 1)) 2 = 0
  by_cases hR : R = 0
  · subst R
    have hh := fderiv_equivariant (hV.differentiable (by simp)) hrot
      Real.pi !₂[0, 0, Z] (e 1)
    have hx : rot Real.pi !₂[0, 0, Z] = !₂[0, 0, Z] := by
      ext i
      fin_cases i <;> simp [rot]
    have he : rot Real.pi (e 1) = -e 1 := by
      ext i
      fin_cases i <;> simp [rot, e_apply]
    rw [hx, he, map_neg] at hh
    have hz := congrArg (fun y : Space => y 2) hh
    simp [rot] at hz
    linarith
  · have haxis : AxisymmetricVelocity (fun q : SpaceTime => V q.2) 0 := hrot
    have hh := fderiv_angular_eq haxis (hV.differentiable (by simp) !₂[R, 0, Z])
    have hx : angular !₂[R, 0, Z] = R • e 1 := by
      ext i
      fin_cases i <;> simp [angular, e_apply]
    rw [hx, map_smul] at hh
    have hz : R * (fderiv ℝ V !₂[R, 0, Z] (e 1)) 2 = 0 := by
      simpa [angular, PiLp.smul_apply] using congrArg (fun y : Space => y 2) hh
    exact (mul_eq_zero.mp hz).resolve_left hR

/-- The actual receiver is azimuthal even at zero signed radius. -/
theorem axialCurl_on_meridian (V : Space → Space) (hV : ContDiff ℝ ∞ V)
    (hrot : ∀ θ x, V (rot θ x) = rot θ (V x)) (R Z : ℝ) :
    axialCurl V !₂[R, 0, Z] = !₂[0, -(fderiv ℝ V !₂[R, 0, Z] (e 0)) 2, 0] := by
  ext i
  fin_cases i
  · exact axialCurl_first_zero V hV hrot R Z
  · simp [axialCurl]
  · simp [axialCurl]

private theorem inner_meridional_zero {V F : Space → Space}
    (hV : ∀ θ x, V (rot θ x) = rot θ (V x)) (hF : ContDiff ℝ ∞ F)
    (hFr : ∀ θ x, F (rot θ x) = rot θ (F x)) (x : Space) :
    ⟪meridional V x, axialCurl F x⟫_ℝ = 0 := by
  obtain ⟨R, θ, _, hx⟩ := exists_meridian_orbit x
  rw [hx, meridional_equivariant hV, axialCurl_equivariant (hF.differentiable (by simp)) hFr,
    inner_rot, meridional_on_plane V _ (by simp), axialCurl_on_meridian F hF hFr]
  simp [PiLp.inner_apply, Fin.sum_univ_three]

/-- Both complete bulk pairings retain only the original field's own
swirl. The derivative receiver is not supplied as an independent tensor. -/
theorem swirl_pairings (V : Space → Space) (hV : ContDiff ℝ ∞ V)
    (hrot : ∀ θ x, V (rot θ x) = rot θ (V x)) (x : Space) :
    ⟪V x, axialCurl V x⟫_ℝ = ⟪swirl V x, axialCurl V x⟫_ℝ ∧
      ⟪V x, vectorPartial (axialCurl V) 2 x⟫_ℝ =
        ⟪swirl V x, vectorPartial (axialCurl V) 2 x⟫_ℝ := by
  have h0 := inner_meridional_zero hrot hV hrot x
  have h1 := inner_meridional_zero hrot (vectorPartial_smooth V hV 2)
    (axialPartial_equivariant (hV.differentiable (by simp)) hrot) x
  rw [← vectorPartial_axialCurl V hV 2 x] at h1
  have he : V x = meridional V x + swirl V x := by
    ext i
    simp only [meridional, swirl, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  constructor
  · rw [he, inner_add_left, h0, zero_add]
  · rw [he, inner_add_left, h1, zero_add]

end Mettapedia.FluidDynamics.NavierStokes.CIVMixedSwirlPairing
