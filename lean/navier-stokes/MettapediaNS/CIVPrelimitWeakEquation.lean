import MettapediaNS.CIVPrelimitPotentialEquation
import MettapediaNS.CIVActualCurlForceLimit

/-!
# Original unforced fluid supplies the tested prelimit equation

One supplied exhausting representative family supplies the actual mean,
scalar, pressure, momentum germ and internally generated force. The
original essential weighted defect gives the force price used to remove
the actual normalized curl distribution on each fixed off-axis test.
The index limit precedes removal of the axis cutoff. No equation outside
the original-fluid agreement region is assumed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVPrelimitWeakEquation

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open CIVPotentialLift CIVCirculation CIVCirculationComparison CIVComponentRescaling CIVRawScalarSources
open CIVRawPotentialVorticity CIVAngularEquation CIVAngularSmooth CIVActualMeanWeakEquation
open CIVRawLiftEquation CIVActualCurlForceLimit CIVRawPotentialRescaling CIVPrelimitPressure
open CIVPrelimitPotentialEquation
open scoped Topology ContDiff NNReal

/-- The original local unforced flow supplies the weak PDE and removal
of its actual force on every fixed off-axis test in a compact cylinder.
All pressure and scalar equations are conclusions from the original
fluid, rather than independent prelimit hypotheses. -/
theorem weak_equation_and_force_limit_of_actual_extensions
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
    (hδ0 : Tendsto δ atTop (𝓝 0)) (hμ0 : Tendsto (fun n => ℓ n / δ n) atTop (𝓝 0))
    (hmargin : M < r) (hc : ∀ᶠ n in atTop, |c n| ≤ M)
    {T L b : ℝ} (hb : 0 < b)
    {Φ : ℝ × LiftSpace → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ)
    (hs : ∀ z ∈ tsupport Φ,
      z.1 ∈ Icc (-T) (-b) ∧ (‖z.2.1‖, z.2.2) ∈ box L ∧ 0 < ‖z.2.1‖) :
    (∀ᶠ n in atTop,
      (∫ t, ∫ y, jointWeakIntegrand (δ n)
        (rawLift (normalizedPotential (meanVelocity (G n)) (ℓ n) (δ n) (c n)))
        (fun z => rawLift (swirlCoefficient (meanVelocity (G n)) (ℓ n) (δ n) (c n)) z ^ 2)
        (rawDrift (normalizedRadial (meanVelocity (G n)) (ℓ n) (δ n) (c n))
          (normalizedAxial (meanVelocity (G n)) (ℓ n) (δ n) (c n)))
        (fun z => -2 * rawLift (normalizedRadial (meanVelocity (G n)) (ℓ n) (δ n) (c n)) z) Φ (t, y)) =
          -(∫ z : ℝ × LiftSpace, Φ z * normalizedCurl (internalForce (G n)) (ℓ n) (δ n) (c n) z)) ∧
    (∀ n, Integrable (fun z => normalizedCurl (internalForce (G n)) (ℓ n) (δ n) (c n) z * Φ z) volume) ∧
    Tendsto (fun n => ∫ z : ℝ × LiftSpace,
      normalizedCurl (internalForce (G n)) (ℓ n) (δ n) (c n) z * Φ z) atTop (𝓝 0) := by
  have hG : ∀ n, ContDiff ℝ ∞ (G n) := fun n => (hdata n).1
  have hP := pressure_fields_of_actual_extensions hp heq hdata hℓ hℓ0 hμ0 hmargin hc
  have hJ := equation_and_force_price_of_actual_extensions hu hp heq hdiv hE hε hdata hcover
    hℓ hδ hℓ0 hμ0 hmargin hc T L b hb
  have hbound : ∀ᶠ n in atTop, ∀ z ∈ tsupport Φ,
      (ℓ n) ^ 3 * ‖internalForce (G n) ((ℓ n) ^ 2 * z.1,
        physicalSample (ℓ n) (δ n) (c n) (‖z.2.1‖, z.2.2))‖ ≤
          ((ε ^ 2 / (b * Real.sqrt b)).toNNReal : ℝ) := by
    filter_upwards [hJ] with n hn z hz
    exact ((hn z.1 (hs z hz).1 (‖z.2.1‖, z.2.2) (hs z hz).2.1 (hs z hz).2.2).2.2).trans
      (Real.le_coe_toNNReal _)
  obtain ⟨a, ha, has⟩ := CIVOffAxisProfiles.exists_threshold hΦc.isCompact
    (fun z hz => (hs z hz).2.2)
  have hforceLimit := internal_force_pairing_tendsto_zero hG hℓ hδ hδ0 ha hΦ hΦc has
    (ε ^ 2 / (b * Real.sqrt b)).toNNReal hbound
  refine ⟨?_, hforceLimit⟩
  filter_upwards [hJ, hP.2 T L b hb] with n hnJ hnP
  let v := meanVelocity (G n)
  have hv : ContDiff ℝ ∞ v := meanVelocity_contDiff (hG n)
  have hrot : ∀ q : SpaceTime, ∀ θ, v (q.1, SwirlBudget.rot θ q.2) = SwirlBudget.rot θ (v q) := by
    intro q θ
    exact AveragedSwirl.meanVel_rot ((hG n).continuous.comp
      (continuous_const.prodMk continuous_id)) θ q.2
  have hdivG (z : ℝ × LiftSpace) (hz : z ∈ tsupport Φ) :
      spatialDivergence v ((ℓ n) ^ 2 * z.1)
        (physicalSample (ℓ n) (δ n) (c n) (‖z.2.1‖, z.2.2)) = 0 := by
    have hd := (hnJ z.1 (hs z hz).1 (‖z.2.1‖, z.2.2) (hs z hz).2.1 (hs z hz).2.2).2.1
    rw [normalized_meridianDivergence_eq_actual hv hrot (ne_of_gt (hℓ n)) (ne_of_gt (hδ n))
      (p := (z.1, (‖z.2.1‖, z.2.2))) (ne_of_gt (hs z hz).2.2)] at hd
    exact (mul_eq_zero.mp hd).resolve_left (pow_ne_zero _ (ne_of_gt (hℓ n)))
  have hforceG (z : ℝ × LiftSpace) (hz : z ∈ tsupport Φ) :
      (fun y => navierStokesResidual v (meanPressure (CIVPressureGauge.canonicalPressure (G n)))
        ((ℓ n) ^ 2 * z.1) y) =ᶠ[𝓝 (physicalSample (ℓ n) (δ n) (c n) (‖z.2.1‖, z.2.2))]
          (fun y => internalForce (G n) ((ℓ n) ^ 2 * z.1, y)) := by
    let q : SpaceTime := ((ℓ n) ^ 2 * z.1, physicalSample (ℓ n) (δ n) (c n) (‖z.2.1‖, z.2.2))
    have he : (fun w : SpaceTime => navierStokesResidual v
        (meanPressure (CIVPressureGauge.canonicalPressure (G n))) w.1 w.2)
          =ᶠ[𝓝 q] internalForce (G n) :=
      (hnP z.1 (hs z hz).1 (‖z.2.1‖, z.2.2) (hs z hz).2.1).2.2.2
    have ht : Tendsto (fun y : Space => (q.1, y)) (𝓝 q.2) (𝓝 q) := by
      have hh : Continuous (fun y : Space => (q.1, y)) := continuous_const.prodMk continuous_id
      exact hh.continuousAt.tendsto
    have hslice := he.comp_tendsto ht
    exact hslice
  let : (volume : Measure LiftSpace).IsAddHaarMeasure := by
    change Measure.IsAddHaarMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin 4))).prod (volume : Measure ℝ))
    infer_instance
  exact actual_mean_weak_equation (hG n) (ne_of_gt (hℓ n)) (ne_of_gt (hδ n)) volume
    hΦ hΦc (fun z hz => (hs z hz).2.2) hdivG hforceG

end Mettapedia.FluidDynamics.NavierStokes.CIVPrelimitWeakEquation
