import MettapediaNS.CIVRawPotentialVorticity
import MettapediaNS.CIVPrelimitComponentBounds

/-!
# Original CIV bounds control the actual potential-vorticity scalar

The supplied smooth family is the same one agreeing with the original
angular mean on exhausting neighbourhoods. Its actual scalar, including
the axis trace, has a common bound on every fixed preterminal cylinder.
The bound is independent of the cylinder's spatial radius. Neighbourhood
agreement also preserves this scalar through the axis.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVActualPotentialBounds

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open CIVAngularEquation CIVAngularSmooth CIVComponentRescaling CIVPartialDiffusion
open CIVCirculation CIVCirculationComparison CIVPrelimitComponentBounds
open CIVRawPotentialVorticity CIVRawCirculationRescaling
open scoped Topology ContDiff

/-- Matching the actual velocity on a neighbourhood retains the scalar's
derivative-valued axis trace as well as every off-axis observation. -/
theorem normalizedPotential_eventuallyEq {u v : VelocityField} {p : ProfilePoint}
    (ℓ δ c : ℝ)
    (heq : u =ᶠ[𝓝 (ℓ ^ 2 * p.1, physicalSample ℓ δ c p.2)] v) :
    normalizedPotential u ℓ δ c =ᶠ[𝓝 p] normalizedPotential v ℓ δ c := by
  have hR := directional_eventuallyEq (scaled_component_eventuallyEq ℓ δ c ℓ 0 heq) 1
  have hZ := directional_eventuallyEq (scaled_component_eventuallyEq ℓ δ c (ℓ * δ) 2 heq) 0
  have hn : numerator δ (scaled ℓ δ c ℓ (component u 0))
      (scaled ℓ δ c (ℓ * δ) (component u 2)) =ᶠ[𝓝 p]
      numerator δ (scaled ℓ δ c ℓ (component v 0))
        (scaled ℓ δ c (ℓ * δ) (component v 2)) := by
    filter_upwards [hR, hZ] with q hqR hqZ
    simp only [numerator, hqR, hqZ]
  exact CIVSmoothAxisDivision.axisQuotient_eventuallyEq hn

private theorem time_power_le {t b γ : ℝ} (hb : 0 < b) (ht : t ≤ -b) (hγ : 0 ≤ γ) :
    (-t) ^ (-γ) ≤ b ^ (-γ) :=
  Real.rpow_le_rpow_of_nonpos hb (by linarith) (neg_nonpos.mpr hγ)

/-- The full original component bounds provide the actual scalar bound
for the same supplied family. No force or force-derivative hypothesis is
needed for this spatial estimate. The constant contains no T or L. -/
theorem potential_bound_of_actual_mean_germs {u : VelocityField} {G : ℕ → VelocityField}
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
    ∀ T L b : ℝ, 0 < b → ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) (-b), ∀ x ∈ box L,
      |normalizedPotential (meanVelocity (G n)) (ℓ n) ((ℓ n) ^ (2 * h)) (c n) (t, x)| ≤
        C * (b ^ (-(3 / 2 - h)) + b ^ (-(3 / 2 + h))) := by
  intro T L b hb
  have hsmall : ∀ᶠ n in atTop, ℓ n ≤ 1 :=
    (hℓ0.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))).mono (fun _ h => h.le)
  filter_upwards [component_bounds_of_actual_mean_germs hu hbound hℓ hℓ0 hh hhhalf hmargin hc
    hmatch T L b hb, hsmall] with n hn hn1 t ht x hx
  let δ := (ℓ n) ^ (2 * h)
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg (hℓ n).le _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one (hℓ n).le hn1 (by linarith)
  have hmean := meanVelocity_contDiff (hG n)
  have hrot : ∀ q : SpaceTime, ∀ θ,
      meanVelocity (G n) (q.1, SwirlBudget.rot θ q.2) =
        SwirlBudget.rot θ (meanVelocity (G n) q) := by
    intro q θ
    exact AveragedSwirl.meanVel_rot ((hG n).continuous.comp (continuous_const.prodMk continuous_id)) θ q.2
  have hsegment (ρ : ℝ) (hρ : ρ ∈ Icc 0 L) : (ρ, x.2) ∈ box L := ⟨hρ, hx.2⟩
  have hA : ∀ ρ ∈ Icc 0 L, |directional (spaceDirection 0) (directional (spaceDirection 1)
      (scaled (ℓ n) δ (c n) (ℓ n) (component (meanVelocity (G n)) 0))) (t, (ρ, x.2))| ≤
        C * b ^ (-(3 / 2 - h)) := by
    intro ρ hρ
    have ha := (hn t ht (ρ, x.2) (hsegment ρ hρ) 0).2.2 0 1
    rw [component_amplitude (hℓ n) h 0] at ha
    have he : componentWeight h 0 + spaceWeight h 0 / 2 + spaceWeight h 1 / 2 = 3 / 2 - h := by
      norm_num [componentWeight, spaceWeight]
      ring
    rw [he] at ha
    exact ha.trans (mul_le_mul_of_nonneg_left (time_power_le hb ht.2 (by linarith)) hC)
  have hB : ∀ ρ ∈ Icc 0 L, |directional (spaceDirection 0) (directional (spaceDirection 0)
      (scaled (ℓ n) δ (c n) (ℓ n * δ) (component (meanVelocity (G n)) 2))) (t, (ρ, x.2))| ≤
        C * b ^ (-(3 / 2 + h)) := by
    intro ρ hρ
    have ha := (hn t ht (ρ, x.2) (hsegment ρ hρ) 2).2.2 0 0
    rw [component_amplitude (hℓ n) h 2] at ha
    simp only [show (2 : Fin 3) ≠ 0 by decide, ite_false] at ha
    have he : componentWeight h 2 + spaceWeight h 0 / 2 + spaceWeight h 0 / 2 = 3 / 2 + h := by
      simp only [componentWeight, spaceWeight, show (2 : Fin 3) ≠ 0 by decide, ite_false, ite_true]
      ring
    rw [he] at ha
    exact ha.trans (mul_le_mul_of_nonneg_left (time_power_le hb ht.2 (by linarith)) hC)
  have hq := normalizedPotential_abs_le hmean hrot (ℓ n) δ (c n) hx.1 hA hB
  have hδsq : δ ^ 2 ≤ 1 := by nlinarith
  have hpos : 0 ≤ C * b ^ (-(3 / 2 - h)) := mul_nonneg hC (Real.rpow_nonneg hb.le _)
  exact hq.trans (by nlinarith [mul_le_mul_of_nonneg_right hδsq hpos])

end Mettapedia.FluidDynamics.NavierStokes.CIVActualPotentialBounds
