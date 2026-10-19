import MettapediaNS.CIVRawPotentialRescaling

/-!
# The actual prelimit scalar equation and its internal force price

One supplied exhausting smooth family retains the original unforced
fluid's momentum, physical divergence, canonical mean pressure and
internally generated force. The normalized scalar equation and the
cubic force-amplitude bound hold together on every eventual fixed
positive-radius cylinder. No uniform derivative of the force is assumed.
The weak passage through the axis is a separate obligation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVPrelimitPotentialEquation

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (ProfilePoint)
open _root_.NavierStokes.SpatialCurl
open CIVComponentRescaling CIVCirculation CIVCirculationComparison CIVAngularEquation CIVAngularSmooth
open CIVPrelimitExtensions CIVPrelimitPressure CIVRawPotentialVorticity CIVActualMeridianMomentum
open CIVRawPotentialRescaling
open scoped Topology ContDiff

/-- The actual scalar PDE, actual incompressibility and the uniform
internal force amplitude come from the SAME original-fluid family.
The final force curl is not claimed uniformly bounded. -/
theorem equation_and_force_price_of_actual_extensions
    {u : VelocityField} {p : PressureField} {G : ℕ → VelocityField} {Ω : ℕ → Set SpaceTime}
    {ℓ δ c : ℕ → ℝ} {r M ε : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r))
    (hp : ∀ s ∈ Ioo (-(r ^ 2)) 0,
      ContDiffOn ℝ 1 (fun y : Space => p (s, y)) (ball (0 : Space) r))
    (heq : ∀ s ∈ Ioo (-(r ^ 2)) 0, ∀ y ∈ ball (0 : Space) r,
      navierStokesResidual u p s y = 0)
    (hdiv : ∀ q ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r, spatialDivergence u q.1 q.2 = 0)
    (hE : ∀ᵐ q ∂volume.restrict (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r), weightedDefect u q ≤ ε)
    (hε : 0 ≤ ε)
    (hdata : ∀ n, ContDiff ℝ ∞ (G n) ∧ IsOpen (Ω n) ∧
      Ω n ⊆ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r ∧
      (∀ q ∈ Ω n, ∀ θ, (q.1, SwirlBudget.rot θ q.2) ∈ Ω n) ∧ EqOn u (G n) (Ω n) ∧
      ((ℓ n) ^ 4 < r ^ 2 / 2 →
        Icc (-(r ^ 2) / 2) (-((ℓ n) ^ 4)) ×ˢ closedBall (0 : Space) ((M + r) / 2) ⊆ Ω n))
    (hcover : ∀ T L b : ℝ, 0 < b → ∀ᶠ n in atTop,
      ∀ t ∈ Icc (-T) (-b), ∀ x ∈ box L,
        ((ℓ n) ^ 2 * t, physicalSample (ℓ n) (δ n) (c n) x) ∈ Ω n)
    (hℓ : ∀ n, 0 < ℓ n) (hδ : ∀ n, 0 < δ n) (hℓ0 : Tendsto ℓ atTop (𝓝 0))
    (hμ0 : Tendsto (fun n => ℓ n / δ n) atTop (𝓝 0))
    (hmargin : M < r) (hc : ∀ᶠ n in atTop, |c n| ≤ M) :
    ∀ T L b : ℝ, 0 < b → ∀ᶠ n in atTop,
      ∀ t ∈ Icc (-T) (-b), ∀ x ∈ box L, 0 < x.1 →
        potentialOperator (δ n)
          (scaled (ℓ n) (δ n) (c n) (ℓ n) (component (meanVelocity (G n)) 0))
          (scaled (ℓ n) (δ n) (c n) (ℓ n * δ n) (component (meanVelocity (G n)) 2))
          (CIVRawScalarSources.swirlCoefficient (meanVelocity (G n)) (ℓ n) (δ n) (c n))
          (normalizedPotential (meanVelocity (G n)) (ℓ n) (δ n) (c n)) (t, x) =
            (ℓ n) ^ 5 * δ n * spatialCurl (internalForce (G n))
              ((ℓ n) ^ 2 * t, physicalSample (ℓ n) (δ n) (c n) x) 1 / (ℓ n * x.1) ∧
        meridianDivergence
          (scaled (ℓ n) (δ n) (c n) (ℓ n) (component (meanVelocity (G n)) 0))
          (scaled (ℓ n) (δ n) (c n) (ℓ n * δ n) (component (meanVelocity (G n)) 2)) (t, x) = 0 ∧
        (ℓ n) ^ 3 * ‖internalForce (G n)
          ((ℓ n) ^ 2 * t, physicalSample (ℓ n) (δ n) (c n) x)‖ ≤ ε ^ 2 / (b * Real.sqrt b) := by
  have hpressure := pressure_fields_of_actual_extensions
    (u := u) (p := p) (G := G) (Ω := Ω) (ℓ := ℓ) (δ := δ) (c := c)
    hp heq hdata hℓ hℓ0 hμ0 hmargin hc
  intro T L b hb
  have hprice := CIVOriginalRescaling.eventually_mean_equation_and_force_bound
    (u := u) (p := p) (ℓ := ℓ) (δ := δ) (c := c) (r := r) (M := M)
    (hu.of_le (by simp)) hp heq hE hε hℓ hℓ0 hμ0 hmargin hc (T := T) (L := L) hb
  filter_upwards [hpressure.2 T L b hb, hcover T L b hb, hprice] with n hnP hnΩ hnA t ht x hx hR
  let q : SpaceTime := ((ℓ n) ^ 2 * t, physicalSample (ℓ n) (δ n) (c n) x)
  have hqΩ : q ∈ Ω n := hnΩ t ht x hx
  have hq : q ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r := (hdata n).2.2.1 hqΩ
  have hmatch := mean_force_germs_of_extension (hdata n).2.1 (hdata n).2.2.2.1
    (hdata n).2.2.2.2.1 hqΩ
  have hdivorig : spatialDivergence (meanVelocity u) q.1 q.2 = 0 :=
    CIVAngularLocal.mean_incompressible_on_cylinder (hu.of_le (by simp)) hq.1
      (mem_ball_zero_iff.mp hq.2) (fun y hy => hdiv (q.1, y) ⟨hq.1, hy⟩)
  have hdivG : spatialDivergence (meanVelocity (G n)) q.1 q.2 = 0 :=
    (CIVAngularLocal.divergence_congr_of_eventuallyEq hmatch.2.1).symm.trans hdivorig
  have hmomentumST : (fun z : SpaceTime => navierStokesResidual (meanVelocity (G n))
      (meanPressure (CIVPressureGauge.canonicalPressure (G n))) z.1 z.2)
        =ᶠ[𝓝 q] internalForce (G n) := (hnP t ht x hx).2.2.2
  have hslice : Tendsto (fun y : Space => (q.1, y)) (𝓝 q.2) (𝓝 q) := by
    have hcont : Continuous (fun y : Space => (q.1, y)) := continuous_const.prodMk continuous_id
    exact hcont.continuousAt.tendsto
  have hmomentum := hmomentumST.comp_tendsto hslice
  have hrot : ∀ z : SpaceTime, ∀ θ, meanVelocity (G n) (z.1, SwirlBudget.rot θ z.2) =
      SwirlBudget.rot θ (meanVelocity (G n) z) := by
    intro z θ
    exact AveragedSwirl.meanVel_rot ((hdata n).1.continuous.comp
      (continuous_const.prodMk continuous_id)) θ z.2
  refine ⟨potentialOperator_actual_mean (g := G n) (ℓ := ℓ n) (δ := δ n) (c := c n)
      (p := (t, x)) (hdata n).1 (ne_of_gt (hℓ n)) (ne_of_gt (hδ n))
      (ne_of_gt hR) hdivG hmomentum, ?_, ?_⟩
  · rw [normalized_meridianDivergence_eq_actual (v := meanVelocity (G n))
      (ℓ := ℓ n) (δ := δ n) (c := c n) (p := (t, x)) (meanVelocity_contDiff (hdata n).1) hrot
      (ne_of_gt (hℓ n)) (ne_of_gt (hδ n)) (ne_of_gt hR), hdivG, mul_zero]
  · have ha := (hnA t ht x hx).2.2
    change (ℓ n) ^ 3 * ‖internalForce u q‖ ≤ _ at ha
    rw [hmatch.2.2.eq_of_nhds] at ha
    exact ha

end Mettapedia.FluidDynamics.NavierStokes.CIVPrelimitPotentialEquation
