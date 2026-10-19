import MettapediaNS.CIVAxisStretchingBound
import MettapediaNS.CIVMeridionalSmallness

/-!
# The physical meridional size in the actual stretching estimate

The four Cartesian coefficients are the same signed-radius derivatives
and radial coefficient already controlled by geometric rigidity. The
identity is local on the original fluid. The radial quotient is used
only away from the axis; the existing physical observer retains its
derivative-defined axis value.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVMeanMeridionalSize

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement (VelocityField SpaceTime)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open SwirlBudget AveragedSwirl CIVAngularEquation CIVAngularSmooth CIVAngularLocal
open CIVActualCirculation CIVActualMeridianMomentum CIVComponentRescaling CIVSwirlAxisBound
open CIVPartialDiffusion
open CIVRecedingPhysicalObservers CIVAxisStretchingBound CIVAngularTensor
open EulerSmoothLimit
open scoped Topology ContDiff InnerProductSpace

private theorem pack_eq (R Z : ℝ) : pack R 0 Z = !₂[R, 0, Z] := by
  ext i
  fin_cases i <;> simp [pack, _root_.NavierStokes.ProblemStatement.coordinateVector]

private theorem global_size_eq {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    {t R Z : ℝ} (hR : R ≠ 0) :
    physicalMeridionalSize v (t, (R, Z)) =
      |(fderiv ℝ (fun y => v (t, y)) !₂[R, 0, Z] (e 2)) 2| + |v (t, !₂[R, 0, Z]) 0 / R| +
      |(fderiv ℝ (fun y => v (t, y)) !₂[R, 0, Z] (e 0)) 0| +
      |(fderiv ℝ (fun y => v (t, y)) !₂[R, 0, Z] (e 2)) 0| := by
  simp [physicalMeridionalSize, component_first_axial hv, component_first_radial hv,
    CIVActualPotentialEquation.radialCoefficient, axisQuotient, hR, component, meridian, pack_eq]

private theorem global_axial_le {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    (t R Z : ℝ) :
    |(fderiv ℝ (fun y => v (t, y)) !₂[R, 0, Z] (e 2)) 2| ≤
      physicalMeridionalSize v (t, (R, Z)) := by
  have hh : |directional (spaceDirection 1) (component v 2) (t, (R, Z))| ≤
      physicalMeridionalSize v (t, (R, Z)) := by
    unfold physicalMeridionalSize
    linarith [abs_nonneg (CIVActualPotentialEquation.radialCoefficient v (t, (R, Z))),
      abs_nonneg (directional (spaceDirection 0) (component v 0) (t, (R, Z))),
      abs_nonneg (directional (spaceDirection 1) (component v 0) (t, (R, Z)))]
  simpa only [component_first_axial hv, meridian, pack_eq] using hh

/-- The exact physical observer, with no global regularity hypothesis
on the original velocity. -/
theorem size_eq_cartesian_on_cylinder {v : VelocityField} {a b r t R Z : ℝ}
    (hv : ContDiffOn ℝ ∞ v (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hx : ‖!₂[R, 0, Z]‖ < r) (hR : R ≠ 0) :
    physicalMeridionalSize v (t, (R, Z)) =
      |(fderiv ℝ (fun y => v (t, y)) !₂[R, 0, Z] (e 2)) 2| + |v (t, !₂[R, 0, Z]) 0 / R| +
      |(fderiv ℝ (fun y => v (t, y)) !₂[R, 0, Z] (e 0)) 0| +
      |(fderiv ℝ (fun y => v (t, y)) !₂[R, 0, Z] (e 2)) 0| := by
  obtain ⟨O, ho, hxo, _, _, g, hg, hvg⟩ :=
    CIVLocalCutoff.exists_cylinder_extension (⊤ : ℕ∞) hv ht hx
  have he : v =ᶠ[𝓝 (t, !₂[R, 0, Z])] g :=
    Filter.mem_of_superset (ho.mem_nhds hxo) (fun _ h => hvg h)
  have hs : (fun y => v (t, y)) =ᶠ[𝓝 !₂[R, 0, Z]] fun y => g (t, y) :=
    he.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have he' : v =ᶠ[𝓝 (t, pack R 0 Z)] g := by simpa only [pack_eq] using he
  rw [physicalMeridionalSize_congr (p := (t, (R, Z))) he', hs.fderiv_eq, hs.eq_of_nhds]
  exact global_size_eq hg hR

/-- Axial stretching is paid by the same observer even on the axis;
no radial quotient or omitted axis value is needed. -/
theorem axial_derivative_le_size_on_cylinder {v : VelocityField} {a b r t R Z : ℝ}
    (hv : ContDiffOn ℝ ∞ v (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hx : ‖!₂[R, 0, Z]‖ < r) :
    |(fderiv ℝ (fun y => v (t, y)) !₂[R, 0, Z] (e 2)) 2| ≤
      physicalMeridionalSize v (t, (R, Z)) := by
  obtain ⟨O, ho, hxo, _, _, g, hg, hvg⟩ :=
    CIVLocalCutoff.exists_cylinder_extension (⊤ : ℕ∞) hv ht hx
  have he : v =ᶠ[𝓝 (t, !₂[R, 0, Z])] g :=
    Filter.mem_of_superset (ho.mem_nhds hxo) (fun _ h => hvg h)
  have hs : (fun y => v (t, y)) =ᶠ[𝓝 !₂[R, 0, Z]] fun y => g (t, y) :=
    he.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have he' : v =ᶠ[𝓝 (t, pack R 0 Z)] g := by simpa only [pack_eq] using he
  rw [physicalMeridionalSize_congr (p := (t, (R, Z))) he', hs.fderiv_eq]
  exact global_axial_le hg t R Z

/-- The already controlled physical observer pays all four good
coefficients of the original mean's pointwise stretching estimate. -/
theorem actual_mean_stretching_of_size {u : VelocityField} {a b r t R Z p : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hx : ‖!₂[R, 0, Z]‖ < r) (hp : 0 < p) :
    let V := meanVel (fun y => u (t, y))
    let x : Space := !₂[R, 0, Z]
    let Ω := curlField V x
    ⟪Ω, fderiv ℝ V x Ω⟫_ℝ ≤ p * derivativeSq (curlField V) x +
      (physicalMeridionalSize (meanVelocity u) (t, (R, Z)) + ((V x) 1) ^ 2 / p) * ‖Ω‖ ^ 2 +
      |(fderiv ℝ V x (e 0)) 2 * (Ω 0) * (Ω 2)| := by
  have hh := actual_mean_stretching_bound (hu.of_le (by simp)) ht hR hx hp
  have hg := size_eq_cartesian_on_cylinder (meanVelocity_contDiffOn_cylinder hu) ht hx hR.ne'
  simp only [meanVelocity] at hg
  dsimp only at hh ⊢
  rw [hg]
  convert! hh using 1
  ring

/-- The already controlled physical observer pays all four good
coefficients of the original mean's pointwise stretching estimate. -/
theorem actual_mean_signed_stretching_of_size {u : VelocityField} {a b r t R Z p : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hx : ‖!₂[R, 0, Z]‖ < r) (hp : 0 < p) :
    let V := meanVel (fun y => u (t, y))
    let x : Space := !₂[R, 0, Z]
    let Ω := curlField V x
    ⟪Ω, fderiv ℝ V x Ω⟫_ℝ ≤ p * derivativeSq (curlField V) x +
      (physicalMeridionalSize (meanVelocity u) (t, (R, Z)) + ((V x) 1) ^ 2 / p) * ‖Ω‖ ^ 2 +
      (fderiv ℝ V x (e 0)) 2 * (Ω 0) * (Ω 2) := by
  have hh := actual_mean_stretching_bound_signed (hu.of_le (by simp)) ht hR hx hp
  have hg := size_eq_cartesian_on_cylinder (meanVelocity_contDiffOn_cylinder hu) ht hx hR.ne'
  simp only [meanVelocity] at hg
  dsimp only at hh ⊢
  rw [hg]
  convert! hh using 1
  ring

end Mettapedia.FluidDynamics.NavierStokes.CIVMeanMeridionalSize
