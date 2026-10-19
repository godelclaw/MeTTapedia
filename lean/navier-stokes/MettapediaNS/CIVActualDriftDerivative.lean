import MettapediaNS.CIVRawDerivativeWeak
import MettapediaNS.CIVActualScalarLipschitz

/-!
# Original mean geometry bounds the actual raw drift derivative

The original mean's normalized component bounds and same-family germs
pay a uniform spatial derivative bound on every fixed negative-time
strip. The actual zero radial-velocity trace pays B=-V/R. The bound is
independent of radius and any auxiliary axis cutoff. The same actual
derivative observations satisfy integration by parts through the axis;
classical differentiability there is not asserted. The CIV constant is
an assumption on the evolving mean, not an initial-data reserve.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVActualDriftDerivative

open Set Filter Function MeasureTheory
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open CIVPotentialLift CIVPartialDiffusion CIVComponentRescaling CIVCirculation
open CIVCirculationComparison CIVRawScalarSources CIVRawLiftEquation
open CIVActualMeanWeakEquation CIVActualLiftBounds CIVSwirlAxisBound
open CIVRawCirculationRescaling CIVPrelimitComponentBounds CIVActualScalarLipschitz
open CIVAngularEquation CIVAngularSmooth CIVRawDriftDerivative
open scoped Topology ContDiff

private theorem mean_equivariant {g : VelocityField} (hg : ContDiff ℝ ∞ g) :
    ∀ z : SpaceTime, ∀ θ,
      meanVelocity g (z.1, SwirlBudget.rot θ z.2) = SwirlBudget.rot θ (meanVelocity g z) := by
  intro z θ
  exact AveragedSwirl.meanVel_rot (hg.continuous.comp
    (continuous_const.prodMk continuous_id)) θ z.2

/-- All actual spatial drift derivatives off axis and all 25 measurable
derivative observations through the axis have one bound from original
mean C2, independent of radius. A single eventual prefix covers all
observations, points and times on each fixed cylinder. -/
theorem actual_drift_derivative_bound_of_mean_germs
    {u : VelocityField} {G : ℕ → VelocityField} {ℓ c : ℕ → ℝ} {h r M C : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r))
    (hG : ∀ n, ContDiff ℝ ∞ (G n))
    (hbound : ∀ z : ProfilePoint,
      (z.1, pack z.2.1 0 z.2.2) ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r →
      0 ≤ z.2.1 → ∀ i : Fin 3,
      |component (meanVelocity u) i z| ≤ C * (-z.1) ^ (-componentWeight h i) ∧
      (∀ j : Fin 2, |directional (spaceDirection j) (component (meanVelocity u) i) z| ≤
        C * (-z.1) ^ (-(componentWeight h i + spaceWeight h j / 2))) ∧
      (∀ j k : Fin 2, |directional (spaceDirection j)
        (directional (spaceDirection k) (component (meanVelocity u) i)) z| ≤
        C * (-z.1) ^ (-(componentWeight h i + spaceWeight h j / 2 + spaceWeight h k / 2))))
    (hℓ : ∀ n, 0 < ℓ n) (hℓ0 : Tendsto ℓ atTop (𝓝 0))
    (hh : 0 < h) (hhhalf : h < 1 / 2) (hmargin : M < r)
    (hc : ∀ᶠ n in atTop, |c n| ≤ M) (hC : 0 ≤ C)
    (hmatch : ∀ S L b : ℝ, 0 < b → ∀ᶠ n in atTop, ∀ t ∈ Icc (-S) (-b), ∀ x ∈ box L,
      meanVelocity u =ᶠ[𝓝 ((ℓ n) ^ 2 * t,
        physicalSample (ℓ n) ((ℓ n) ^ (2 * h)) (c n) x)] meanVelocity (G n)) :
    ∀ S L b : ℝ, 0 < b → ∀ᶠ n in atTop, ∀ z : ℝ × LiftSpace,
      z.1 ∈ Icc (-S) (-b) → (‖z.2.1‖, z.2.2) ∈ box L →
      (0 < ‖z.2.1‖ → ‖fderiv ℝ (fun y => CIVOriginalScalarResidual.driftObservation (G n)
        (ℓ n) ((ℓ n) ^ (2 * h)) (c n) (z.1, y)) z.2‖ ≤ 4 * jetConstant C b) ∧
      ∀ i j : CIVDriftCompactness.Coordinate,
        |CIVRawDerivativeObservations.observation
          (normalizedRadial (meanVelocity (G n)) (ℓ n) ((ℓ n) ^ (2 * h)) (c n))
          (normalizedAxial (meanVelocity (G n)) (ℓ n) ((ℓ n) ^ (2 * h)) (c n)) i j z| ≤
            4 * jetConstant C b := by
  have hcomp := component_bounds_of_actual_mean_germs hu hbound hℓ hℓ0 hh hhhalf hmargin hc hmatch
  intro S L b hb
  filter_upwards [hcomp S L b hb] with n hn z ht hx
  let δ := (ℓ n) ^ (2 * h)
  let v := meanVelocity (G n)
  let B := normalizedRadial v (ℓ n) δ (c n)
  let V := scaled (ℓ n) δ (c n) (ℓ n) (component v 0)
  let W := normalizedAxial v (ℓ n) δ (c n)
  have hv : ContDiff ℝ ∞ v := meanVelocity_contDiff (hG n)
  have hrot := mean_equivariant (hG n)
  have hB : ContDiff ℝ ∞ B := normalizedRadial_smooth hv hrot _ _ _
  have hW : ContDiff ℝ ∞ W := normalizedAxial_smooth hv _ _ _
  have hV : (fun p => -p.2.1 * B p) = V := normalizedRadial_velocity hv hrot _ _ _
  have hfirst (x : CIVCirculation.Plane) (hx' : x ∈ box L) (i : Fin 3) (j : Fin 2) :
      |directional (spaceDirection j)
        (scaled (ℓ n) δ (c n) ((ℓ n) ^ (2 * componentWeight h i)) (component v i)) (z.1, x)| ≤
          jetConstant C b := by
    have he := first_exponent_bounds hh.le hhhalf.le i j
    exact ((hn z.1 ht x hx' i).2.1 j).trans
      (time_power_le_jetConstant hC hb ht.2 he.1 he.2)
  have hVfirst (x : CIVCirculation.Plane) (hx' : x ∈ box L) (j : Fin 2) :
      |directional (spaceDirection j) V (z.1, x)| ≤ jetConstant C b := by
    simpa only [component_amplitude (hℓ n) h 0, ite_true] using hfirst x hx' 0 j
  have hWfirst (x : CIVCirculation.Plane) (hx' : x ∈ box L) (j : Fin 2) :
      |directional (spaceDirection j) W (z.1, x)| ≤ jetConstant C b := by
    simpa only [W, normalizedAxial, δ, component_amplitude (hℓ n) h 2,
      show (2 : Fin 3) ≠ 0 by decide, ite_false]
      using hfirst x hx' 2 j
  have haxis : V (z.1, (0, z.2.2)) = 0 := by
    have he := congrFun hV (z.1, (0, z.2.2))
    simpa only [neg_zero, zero_mul] using he.symm
  have hBprice : |rawLift B z| ≤ jetConstant C b := by
    change |rawLift (normalizedRadial v (ℓ n) δ (c n)) z| ≤ _
    rw [normalizedRadial_eq_neg_quotient hv (ne_of_gt (hℓ n))]
    change |-axisQuotient V (z.1, (‖z.2.1‖, z.2.2))| ≤ _
    rw [abs_neg]
    apply abs_axisQuotient_le hx.1 haxis
      (fun _ _ => (scaled_smooth (CIVMeridianProfiles.component_smooth hv 0) _ _ _ _).differentiable
        (by simp) _)
    intro R hR'
    exact hVfirst (R, z.2.2) ⟨hR', hx.2⟩ 0
  have hD : 0 < ‖z.2.1‖ → ‖fderiv ℝ (fun y => rawDrift B W (z.1, y)) z.2‖ ≤
      4 * jetConstant C b := by
    intro hR
    exact norm_fderiv_rawDrift_le_of_velocity hB hW hV hR (jetConstant_nonneg hC hb)
      hBprice (hVfirst (‖z.2.1‖, z.2.2) hx 0) (hVfirst (‖z.2.1‖, z.2.2) hx 1)
      (hWfirst (‖z.2.1‖, z.2.2) hx 0) (hWfirst (‖z.2.1‖, z.2.2) hx 1)
  refine ⟨hD, ?_⟩
  intro i j
  exact CIVRawDerivativeObservations.observation_abs_le hB hW
    (mul_nonneg (by norm_num) (jetConstant_nonneg hC hb)) hD i j

/-- The SAME actual mean's 25 measurable observations are its genuine
spatial weak derivatives through the axis. This calculus identity needs
no independent derivative or divergence hypothesis. -/
theorem actual_derivative_identity {g : VelocityField} (hg : ContDiff ℝ ∞ g)
    (ℓ δ c : ℝ) (i j : CIVDriftCompactness.Coordinate) {Φ : ℝ × LiftSpace → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) :
    Integrable (CIVRawDerivativeWeak.pairing
      (normalizedRadial (meanVelocity g) ℓ δ c) (normalizedAxial (meanVelocity g) ℓ δ c) i j Φ) volume ∧
      (∫ z, CIVRawDerivativeWeak.pairing
        (normalizedRadial (meanVelocity g) ℓ δ c) (normalizedAxial (meanVelocity g) ℓ δ c) i j Φ z) = 0 := by
  exact CIVRawDerivativeWeak.integral_eq_zero
    (normalizedRadial_smooth (meanVelocity_contDiff hg) (mean_equivariant hg) ℓ δ c)
    (normalizedAxial_smooth (meanVelocity_contDiff hg) ℓ δ c) i j hΦ hc

end Mettapedia.FluidDynamics.NavierStokes.CIVActualDriftDerivative
