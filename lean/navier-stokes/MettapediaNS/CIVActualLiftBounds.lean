import MettapediaNS.CIVActualMeanWeakEquation
import MettapediaNS.CIVAxisResidual

/-!
# Actual scalar, drift and trace bounds for uniform axis removal

The SAME original angular-mean C2 bounds pay the actual potential
vorticity, radial/axial drift and nonzero lifted divergence through the
axis. Constants on a fixed negative-time strip do not depend on the axis
cutoff or the chosen spatial radius. The actual first radial derivative
and zero axis trace pay division by radius; no force derivative enters.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVActualLiftBounds

open Set Filter Function MeasureTheory
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open CIVCirculation CIVCirculationComparison CIVPotentialLift CIVPartialDiffusion CIVComponentRescaling
open CIVRawCirculationRescaling CIVRawPotentialVorticity CIVRawScalarSources CIVActualPotentialEquation
open CIVActualMeanWeakEquation CIVRawLiftEquation CIVSwirlAxisBound CIVPrelimitComponentBounds
open CIVAngularEquation CIVAngularSmooth CIVAxisCutoff CIVAxisResidual
open scoped Topology ContDiff

private theorem mean_equivariant {g : VelocityField} (hg : ContDiff ℝ ∞ g) :
    ∀ p : SpaceTime, ∀ θ, meanVelocity g (p.1, SwirlBudget.rot θ p.2) =
      SwirlBudget.rot θ (meanVelocity g p) := by
  intro p θ
  exact AveragedSwirl.meanVel_rot (hg.continuous.comp (continuous_const.prodMk continuous_id)) θ p.2

theorem normalizedRadial_eq_neg_quotient {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    {ℓ δ c : ℝ} (hℓ : ℓ ≠ 0) :
    normalizedRadial v ℓ δ c = fun p => -axisQuotient (scaled ℓ δ c ℓ (component v 0)) p := by
  funext p
  rw [axisQuotient_scaled (CIVMeridianProfiles.component_smooth hv 0) hℓ]
  simp only [normalizedRadial, radialCoefficient, scaled]
  ring

theorem rawDrift_continuous {B W : Profile} (hB : Continuous B) (hW : Continuous W) :
    Continuous (rawDrift B W) :=
  ((rawLift_continuous hB).neg.smul (continuous_fst.comp continuous_snd)).prodMk
    (rawLift_continuous hW)

/-- The norm is paid by the actual normalized velocity components.
This identity remains true on the axis. -/
theorem rawDrift_norm {v : VelocityField} (hv : ContDiff ℝ ∞ v)
    (hrot : ∀ p : SpaceTime, ∀ θ, v (p.1, SwirlBudget.rot θ p.2) = SwirlBudget.rot θ (v p))
    (ℓ δ c : ℝ) (p : Point) :
    ‖rawDrift (normalizedRadial v ℓ δ c) (normalizedAxial v ℓ δ c) p‖ =
      max |scaled ℓ δ c ℓ (component v 0) (p.1, (‖p.2.1‖, p.2.2))|
        |normalizedAxial v ℓ δ c (p.1, (‖p.2.1‖, p.2.2))| := by
  have he := congrArg abs (congrFun (normalizedRadial_velocity hv hrot ℓ δ c)
    (p.1, (‖p.2.1‖, p.2.2)))
  have hr : ‖p.2.1‖ * |normalizedRadial v ℓ δ c (p.1, (‖p.2.1‖, p.2.2))| =
      |scaled ℓ δ c ℓ (component v 0) (p.1, (‖p.2.1‖, p.2.2))| := by
    simpa only [abs_mul, abs_neg, abs_of_nonneg (norm_nonneg _)] using he
  simp only [rawDrift, rawLift, Prod.norm_def, norm_smul, Real.norm_eq_abs, abs_neg]
  rw [mul_comm, hr]

/-- One coefficient bound from the original mean geometry pays q, b
and d on a fixed negative-time strip. There is no radial cutoff parameter. -/
def coefficientBound (C h b : ℝ) : ℝ :=
  C * (b ^ (-(3 / 2 - h)) + b ^ (-(3 / 2 + h))) +
    C * b ^ (-(1 / 2 : ℝ)) + C * b ^ (-(1 / 2 + h)) + 2 * (C * b ^ (-1 : ℝ))

theorem coefficientBound_nonneg {C b : ℝ} (hC : 0 ≤ C) (hb : 0 < b) (h : ℝ) :
    0 ≤ coefficientBound C h b := by
  unfold coefficientBound
  positivity

private theorem time_power_le {t b γ : ℝ} (hb : 0 < b) (ht : t ≤ -b) (hγ : 0 ≤ γ) :
    (-t) ^ (-γ) ≤ b ^ (-γ) :=
  Real.rpow_le_rpow_of_nonpos hb (by linarith) (neg_nonpos.mpr hγ)

/-- Common q/b/d bounds are derived from the original C2 mean geometry,
with the same representative and the same finite discarded prefix. -/
theorem bounds_of_actual_mean_germs {u : VelocityField} {G : ℕ → VelocityField}
    {ℓ c : ℕ → ℝ} {h r M C : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r))
    (hG : ∀ n, ContDiff ℝ ∞ (G n))
    (hbound : ∀ p : ProfilePoint,
      (p.1, pack p.2.1 0 p.2.2) ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r →
      0 ≤ p.2.1 → ∀ i : Fin 3,
      |component (meanVelocity u) i p| ≤ C * (-p.1) ^ (-componentWeight h i) ∧
      (∀ j : Fin 2, |directional (spaceDirection j) (component (meanVelocity u) i) p| ≤
        C * (-p.1) ^ (-(componentWeight h i + spaceWeight h j / 2))) ∧
      (∀ j k : Fin 2, |directional (spaceDirection j)
        (directional (spaceDirection k) (component (meanVelocity u) i)) p| ≤
        C * (-p.1) ^ (-(componentWeight h i + spaceWeight h j / 2 + spaceWeight h k / 2))))
    (hℓ : ∀ n, 0 < ℓ n) (hℓ0 : Tendsto ℓ atTop (𝓝 0))
    (hh : 0 < h) (hhhalf : h < 1 / 2) (hmargin : M < r)
    (hc : ∀ᶠ n in atTop, |c n| ≤ M) (hC : 0 ≤ C)
    (hmatch : ∀ T L b : ℝ, 0 < b → ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) (-b), ∀ x ∈ box L,
      meanVelocity u =ᶠ[𝓝 ((ℓ n) ^ 2 * t,
        physicalSample (ℓ n) ((ℓ n) ^ (2 * h)) (c n) x)] meanVelocity (G n)) :
    ∀ T L b : ℝ, 0 < b → ∀ᶠ n in atTop, ∀ p : Point,
      p.1 ∈ Icc (-T) (-b) → (‖p.2.1‖, p.2.2) ∈ box L →
        |rawLift (normalizedPotential (meanVelocity (G n)) (ℓ n) ((ℓ n) ^ (2 * h)) (c n)) p| ≤
          coefficientBound C h b ∧
        ‖rawDrift (normalizedRadial (meanVelocity (G n)) (ℓ n) ((ℓ n) ^ (2 * h)) (c n))
          (normalizedAxial (meanVelocity (G n)) (ℓ n) ((ℓ n) ^ (2 * h)) (c n)) p‖ ≤
          coefficientBound C h b ∧
        |-2 * rawLift (normalizedRadial (meanVelocity (G n)) (ℓ n) ((ℓ n) ^ (2 * h)) (c n)) p| ≤
          coefficientBound C h b := by
  have hcomp := component_bounds_of_actual_mean_germs hu hbound hℓ hℓ0 hh hhhalf hmargin hc hmatch
  have hscalar := CIVActualPotentialBounds.potential_bound_of_actual_mean_germs
    hu hG hbound hℓ hℓ0 hh hhhalf hmargin hc hC hmatch
  intro T L b hb
  filter_upwards [hcomp T L b hb, hscalar T L b hb] with n hn hnq p ht hx
  let δ := (ℓ n) ^ (2 * h)
  let v := meanVelocity (G n)
  have hv : ContDiff ℝ ∞ v := meanVelocity_contDiff (hG n)
  have hrot := mean_equivariant (hG n)
  let Mq := C * (b ^ (-(3 / 2 - h)) + b ^ (-(3 / 2 + h)))
  let Mv := C * b ^ (-(1 / 2 : ℝ))
  let Mw := C * b ^ (-(1 / 2 + h))
  let Mb := C * b ^ (-1 : ℝ)
  have hMq : 0 ≤ Mq := by dsimp [Mq]; positivity
  have hMv : 0 ≤ Mv := by dsimp [Mv]; positivity
  have hMw : 0 ≤ Mw := by dsimp [Mw]; positivity
  have hMb : 0 ≤ Mb := by dsimp [Mb]; positivity
  have hV : |scaled (ℓ n) δ (c n) (ℓ n) (component v 0) (p.1, (‖p.2.1‖, p.2.2))| ≤ Mv := by
    have ha := (hn p.1 ht (‖p.2.1‖, p.2.2) hx 0).1
    rw [component_amplitude (hℓ n) h 0] at ha
    simp only [ite_true, componentWeight] at ha
    exact ha.trans (mul_le_mul_of_nonneg_left (time_power_le hb ht.2 (by norm_num)) hC)
  have hW : |normalizedAxial v (ℓ n) δ (c n) (p.1, (‖p.2.1‖, p.2.2))| ≤ Mw := by
    have ha := (hn p.1 ht (‖p.2.1‖, p.2.2) hx 2).1
    rw [component_amplitude (hℓ n) h 2] at ha
    simp only [show (2 : Fin 3) ≠ 0 by decide, ite_false, componentWeight] at ha
    exact ha.trans (mul_le_mul_of_nonneg_left (time_power_le hb ht.2 (by linarith)) hC)
  have hVr : ∀ ρ ∈ Icc 0 L, |directional (spaceDirection 0)
      (scaled (ℓ n) δ (c n) (ℓ n) (component v 0)) (p.1, (ρ, p.2.2))| ≤ Mb := by
    intro ρ hρ
    have ha := (hn p.1 ht (ρ, p.2.2) ⟨hρ, hx.2⟩ 0).2.1 0
    rw [component_amplitude (hℓ n) h 0] at ha
    have hw : componentWeight h 0 + spaceWeight h 0 / 2 = 1 := by
      norm_num [componentWeight, spaceWeight]
    rw [hw] at ha
    simp only [ite_true] at ha
    exact ha.trans (mul_le_mul_of_nonneg_left (time_power_le hb ht.2 (by norm_num)) hC)
  have haxis : scaled (ℓ n) δ (c n) (ℓ n) (component v 0) (p.1, (0, p.2.2)) = 0 := by
    rw [component_reconstruction hv hrot 0 (by decide)]
    simp only [scaled, sample, mul_zero, zero_mul]
  have hB : |rawLift (normalizedRadial v (ℓ n) δ (c n)) p| ≤ Mb := by
    rw [normalizedRadial_eq_neg_quotient hv (ne_of_gt (hℓ n))]
    change |-axisQuotient (scaled (ℓ n) δ (c n) (ℓ n) (component v 0))
      (p.1, (‖p.2.1‖, p.2.2))| ≤ Mb
    rw [abs_neg]
    exact abs_axisQuotient_le hx.1 haxis
      (fun _ _ => (scaled_smooth (CIVMeridianProfiles.component_smooth hv 0) _ _ _ _).differentiable (by simp) _)
      hVr
  have hq : |rawLift (normalizedPotential v (ℓ n) δ (c n)) p| ≤ Mq :=
    hnq p.1 ht (‖p.2.1‖, p.2.2) hx
  change _ ≤ Mq + Mv + Mw + 2 * Mb ∧ _ ≤ Mq + Mv + Mw + 2 * Mb ∧ _ ≤ Mq + Mv + Mw + 2 * Mb
  refine ⟨hq.trans (by linarith), ?_, ?_⟩
  · rw [rawDrift_norm hv hrot]
    exact max_le (hV.trans (by linarith)) (hW.trans (by linarith))
  · rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith

/-- The original mean geometry supplies one axis-error constant and one
finite prefix for all cutoffs of every fixed compact test, including
tests meeting the axis. The scalar and all drift/trace fields come from
the SAME original-fluid representatives. -/
theorem near_axis_bound_of_actual_mean_germs {u : VelocityField} {G : ℕ → VelocityField}
    {ℓ c : ℕ → ℝ} {h r M C : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r))
    (hG : ∀ n, ContDiff ℝ ∞ (G n))
    (hbound : ∀ p : ProfilePoint,
      (p.1, pack p.2.1 0 p.2.2) ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r →
      0 ≤ p.2.1 → ∀ i : Fin 3,
      |component (meanVelocity u) i p| ≤ C * (-p.1) ^ (-componentWeight h i) ∧
      (∀ j : Fin 2, |directional (spaceDirection j) (component (meanVelocity u) i) p| ≤
        C * (-p.1) ^ (-(componentWeight h i + spaceWeight h j / 2))) ∧
      (∀ j k : Fin 2, |directional (spaceDirection j)
        (directional (spaceDirection k) (component (meanVelocity u) i)) p| ≤
        C * (-p.1) ^ (-(componentWeight h i + spaceWeight h j / 2 + spaceWeight h k / 2))))
    (hℓ : ∀ n, 0 < ℓ n) (hℓ0 : Tendsto ℓ atTop (𝓝 0))
    (hh : 0 < h) (hhhalf : h < 1 / 2) (hmargin : M < r)
    (hc : ∀ᶠ n in atTop, |c n| ≤ M) (hC : 0 ≤ C)
    (hmatch : ∀ T L b : ℝ, 0 < b → ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) (-b), ∀ x ∈ box L,
      meanVelocity u =ᶠ[𝓝 ((ℓ n) ^ 2 * t,
        physicalSample (ℓ n) ((ℓ n) ^ (2 * h)) (c n) x)] meanVelocity (G n))
    {T L b : ℝ} (hb : 0 < b) {Φ : Point → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ)
    (hs : ∀ p ∈ tsupport Φ, p.1 ∈ Icc (-T) (-b) ∧ (‖p.2.1‖, p.2.2) ∈ box L) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      Integrable (pairing
        (rawLift (normalizedPotential (meanVelocity (G n)) (ℓ n) ((ℓ n) ^ (2 * h)) (c n)))
        (rawDrift (normalizedRadial (meanVelocity (G n)) (ℓ n) ((ℓ n) ^ (2 * h)) (c n))
          (normalizedAxial (meanVelocity (G n)) (ℓ n) ((ℓ n) ^ (2 * h)) (c n)))
        (fun p => -2 * rawLift (normalizedRadial (meanVelocity (G n)) (ℓ n) ((ℓ n) ^ (2 * h)) (c n)) p)
        (nearTest ε Φ)) volume ∧
      |∫ p, pairing
        (rawLift (normalizedPotential (meanVelocity (G n)) (ℓ n) ((ℓ n) ^ (2 * h)) (c n)))
        (rawDrift (normalizedRadial (meanVelocity (G n)) (ℓ n) ((ℓ n) ^ (2 * h)) (c n))
          (normalizedAxial (meanVelocity (G n)) (ℓ n) ((ℓ n) ^ (2 * h)) (c n)))
        (fun p => -2 * rawLift (normalizedRadial (meanVelocity (G n)) (ℓ n) ((ℓ n) ^ (2 * h)) (c n)) p)
        (nearTest ε Φ) p| ≤ D * ε ^ 2 := by
  have hbound' := bounds_of_actual_mean_germs hu hG hbound hℓ hℓ0 hh hhhalf hmargin hc hC hmatch T L b hb
  have hq (n : ℕ) : Continuous
      (rawLift (normalizedPotential (meanVelocity (G n)) (ℓ n) ((ℓ n) ^ (2 * h)) (c n))) :=
    rawLift_continuous (normalizedPotential_smooth (meanVelocity_contDiff (hG n))
      (mean_equivariant (hG n)) _ _ _).continuous
  have hB (n : ℕ) : ContDiff ℝ ∞
      (normalizedRadial (meanVelocity (G n)) (ℓ n) ((ℓ n) ^ (2 * h)) (c n)) :=
    normalizedRadial_smooth (meanVelocity_contDiff (hG n)) (mean_equivariant (hG n)) _ _ _
  have hW (n : ℕ) : ContDiff ℝ ∞
      (normalizedAxial (meanVelocity (G n)) (ℓ n) ((ℓ n) ^ (2 * h)) (c n)) :=
    normalizedAxial_smooth (meanVelocity_contDiff (hG n)) _ _ _
  have hbd : ∀ᶠ n in atTop, ∀ p ∈ tsupport Φ,
      |rawLift (normalizedPotential (meanVelocity (G n)) (ℓ n) ((ℓ n) ^ (2 * h)) (c n)) p| ≤
        coefficientBound C h b ∧
      ‖rawDrift (normalizedRadial (meanVelocity (G n)) (ℓ n) ((ℓ n) ^ (2 * h)) (c n))
        (normalizedAxial (meanVelocity (G n)) (ℓ n) ((ℓ n) ^ (2 * h)) (c n)) p‖ ≤
        coefficientBound C h b ∧
      |-2 * rawLift (normalizedRadial (meanVelocity (G n)) (ℓ n) ((ℓ n) ^ (2 * h)) (c n)) p| ≤
        coefficientBound C h b := by
    filter_upwards [hbound'] with n hn p hp
    exact hn p (hs p hp).1 (hs p hp).2
  obtain ⟨R, hR⟩ := hΦc.isCompact.exists_bound_of_continuousOn
    (continuous_id : Continuous (fun p : Point => p)).continuousOn
  exact uniform_near_axis_bound hq
    (fun n => rawDrift_continuous (hB n).continuous (hW n).continuous)
    (fun n => continuous_const.mul (rawLift_continuous (hB n).continuous))
    (r := max R 0) (M := coefficientBound C h b) (le_max_right _ _)
    (fun p hp => (hR p hp).trans (le_max_left _ _)) (coefficientBound_nonneg hC hb h)
    hbd hΦ hΦc (Subset.refl _)

end Mettapedia.FluidDynamics.NavierStokes.CIVActualLiftBounds
