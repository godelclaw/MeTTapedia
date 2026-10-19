import MettapediaNS.CIVPrelimitScalarSources
import MettapediaNS.CIVPrelimitWeakEquation
import MettapediaNS.CIVAxisRemoval

/-!
# Vanishing of the full actual scalar residual through the axis

The original unforced fluid supplies the same scalar, drift, nonzero
lifted divergence, pressure and internal force on an exhausting family.
The tested equation, amplitude-only force price, actual circulation and
uniform near-axis estimate remove every source. This is the finite-axis
prelimit residual needed for compactness, not a regularity conclusion
or an ordinary ancient Navier--Stokes momentum equation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVOriginalScalarResidual

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (ProfilePoint)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open CIVPotentialLift CIVCirculation CIVCirculationComparison CIVComponentRescaling CIVPartialDiffusion
open CIVRawPotentialVorticity CIVRawScalarSources CIVRawLiftEquation CIVActualMeanWeakEquation
open CIVActualCurlForceLimit CIVAngularEquation CIVAngularSmooth CIVActualLiftBounds
open CIVAxisCutoff CIVAxisResidual CIVAxisRemoval CIVPrelimitExtensions
open scoped Topology ContDiff

/-- Scalar observation of one actual angular-mean representative. -/
def scalarObservation (g : VelocityField) (ℓ δ c : ℝ) : Point → ℝ :=
  rawLift (normalizedPotential (meanVelocity g) ℓ δ c)

def driftObservation (g : VelocityField) (ℓ δ c : ℝ) : Point → LiftSpace :=
  rawDrift (normalizedRadial (meanVelocity g) ℓ δ c) (normalizedAxial (meanVelocity g) ℓ δ c)

/-- Physical incompressibility retains this actual radial-lift trace. -/
def divergenceObservation (g : VelocityField) (ℓ δ c : ℝ) : Point → ℝ :=
  fun z => -2 * rawLift (normalizedRadial (meanVelocity g) ℓ δ c) z

private theorem mean_equivariant {g : VelocityField} (hg : ContDiff ℝ ∞ g) :
    ∀ z : SpaceTime, ∀ θ, meanVelocity g (z.1, SwirlBudget.rot θ z.2) =
      SwirlBudget.rot θ (meanVelocity g z) := by
  intro z θ
  exact AveragedSwirl.meanVel_rot (hg.continuous.comp (continuous_const.prodMk continuous_id)) θ z.2

theorem scalarObservation_continuous {g : VelocityField} (hg : ContDiff ℝ ∞ g) (ℓ δ c : ℝ) :
    Continuous (scalarObservation g ℓ δ c) :=
  rawLift_continuous (normalizedPotential_smooth (meanVelocity_contDiff hg) (mean_equivariant hg) _ _ _).continuous

theorem driftObservation_continuous {g : VelocityField} (hg : ContDiff ℝ ∞ g) (ℓ δ c : ℝ) :
    Continuous (driftObservation g ℓ δ c) :=
  rawDrift_continuous (normalizedRadial_smooth (meanVelocity_contDiff hg) (mean_equivariant hg) _ _ _).continuous
    (normalizedAxial_smooth (meanVelocity_contDiff hg) _ _ _).continuous

theorem divergenceObservation_continuous {g : VelocityField} (hg : ContDiff ℝ ∞ g) (ℓ δ c : ℝ) :
    Continuous (divergenceObservation g ℓ δ c) :=
  continuous_const.mul (rawLift_continuous
    (normalizedRadial_smooth (meanVelocity_contDiff hg) (mean_equivariant hg) _ _ _).continuous)

/-- Exact source signs in the actual tested equation. -/
theorem joint_source_split (g : VelocityField) (ℓ δ c : ℝ) (Φ : Point → ℝ) (z : Point) :
    jointWeakIntegrand δ (scalarObservation g ℓ δ c)
      (fun z => rawLift (swirlCoefficient (meanVelocity g) ℓ δ c) z ^ 2)
      (driftObservation g ℓ δ c) (divergenceObservation g ℓ δ c) Φ z =
      pairing (scalarObservation g ℓ δ c) (driftObservation g ℓ δ c)
        (divergenceObservation g ℓ δ c) Φ z +
      axialPairing (meanVelocity g) ℓ δ c Φ z - swirlPairing (meanVelocity g) ℓ δ c Φ z := by
  simp only [pairing_eq, jointWeakIntegrand, axialPairing, swirlPairing, scalarObservation]
  ring

/-- The full weak equation and its three vanishing sources imply the
surviving off-axis residual limit, for the SAME actual observations. -/
private theorem pairing_limit_of_weak_sources {G : ℕ → VelocityField}
    (hG : ∀ n, ContDiff ℝ ∞ (G n)) (ℓ δ c : ℕ → ℝ)
    {Φ : Point → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ)
    (hweak : ∀ᶠ n in atTop,
      (∫ t, ∫ y, jointWeakIntegrand (δ n) (scalarObservation (G n) (ℓ n) (δ n) (c n))
        (fun z => rawLift (swirlCoefficient (meanVelocity (G n)) (ℓ n) (δ n) (c n)) z ^ 2)
        (driftObservation (G n) (ℓ n) (δ n) (c n))
        (divergenceObservation (G n) (ℓ n) (δ n) (c n)) Φ (t, y)) =
          -(∫ z : Point, Φ z * normalizedCurl (internalForce (G n)) (ℓ n) (δ n) (c n) z))
    (hax : ∀ n, Integrable (axialPairing (meanVelocity (G n)) (ℓ n) (δ n) (c n) Φ) volume)
    (hsw : ∀ n, Integrable (swirlPairing (meanVelocity (G n)) (ℓ n) (δ n) (c n) Φ) volume)
    (hax0 : Tendsto (fun n => ∫ z, axialPairing (meanVelocity (G n)) (ℓ n) (δ n) (c n) Φ z) atTop (𝓝 0))
    (hsw0 : Tendsto (fun n => ∫ z, swirlPairing (meanVelocity (G n)) (ℓ n) (δ n) (c n) Φ z) atTop (𝓝 0))
    (hforce0 : Tendsto (fun n => ∫ z : Point,
      normalizedCurl (internalForce (G n)) (ℓ n) (δ n) (c n) z * Φ z) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, pairing (scalarObservation (G n) (ℓ n) (δ n) (c n))
      (driftObservation (G n) (ℓ n) (δ n) (c n))
      (divergenceObservation (G n) (ℓ n) (δ n) (c n)) Φ z) atTop (𝓝 0) := by
  have hp (n : ℕ) := pairing_integrable (scalarObservation_continuous (hG n) (ℓ n) (δ n) (c n))
    (driftObservation_continuous (hG n) (ℓ n) (δ n) (c n)) (divergenceObservation_continuous (hG n) (ℓ n) (δ n) (c n)) hΦ hc
  have he : ∀ᶠ n in atTop,
      (∫ z, pairing (scalarObservation (G n) (ℓ n) (δ n) (c n))
        (driftObservation (G n) (ℓ n) (δ n) (c n))
        (divergenceObservation (G n) (ℓ n) (δ n) (c n)) Φ z) =
        -(∫ z : Point, normalizedCurl (internalForce (G n)) (ℓ n) (δ n) (c n) z * Φ z) -
        (∫ z, axialPairing (meanVelocity (G n)) (ℓ n) (δ n) (c n) Φ z) +
        (∫ z, swirlPairing (meanVelocity (G n)) (ℓ n) (δ n) (c n) Φ z) := by
    filter_upwards [hweak] with n hn
    let J : Point → ℝ := jointWeakIntegrand (δ n) (scalarObservation (G n) (ℓ n) (δ n) (c n))
      (fun z => rawLift (swirlCoefficient (meanVelocity (G n)) (ℓ n) (δ n) (c n)) z ^ 2)
      (driftObservation (G n) (ℓ n) (δ n) (c n)) (divergenceObservation (G n) (ℓ n) (δ n) (c n)) Φ
    have hsplit : J = fun z => pairing (scalarObservation (G n) (ℓ n) (δ n) (c n))
        (driftObservation (G n) (ℓ n) (δ n) (c n))
        (divergenceObservation (G n) (ℓ n) (δ n) (c n)) Φ z +
        axialPairing (meanVelocity (G n)) (ℓ n) (δ n) (c n) Φ z -
        swirlPairing (meanVelocity (G n)) (ℓ n) (δ n) (c n) Φ z :=
      funext (joint_source_split (G n) (ℓ n) (δ n) (c n) Φ)
    have hi : Integrable J (volume.prod (volume : Measure LiftSpace)) := by
      change Integrable J volume
      rw [hsplit]
      exact ((hp n).add (hax n)).sub (hsw n)
    change (∫ t, ∫ y, J (t, y)) = _ at hn
    rw [← integral_prod _ hi] at hn
    change (∫ z : Point, J z) = _ at hn
    have hInt : (∫ z : Point, J z) =
        (∫ z, pairing (scalarObservation (G n) (ℓ n) (δ n) (c n))
          (driftObservation (G n) (ℓ n) (δ n) (c n))
          (divergenceObservation (G n) (ℓ n) (δ n) (c n)) Φ z) +
        (∫ z, axialPairing (meanVelocity (G n)) (ℓ n) (δ n) (c n) Φ z) -
        (∫ z, swirlPairing (meanVelocity (G n)) (ℓ n) (δ n) (c n) Φ z) := by
      calc
        _ = (∫ z, pairing (scalarObservation (G n) (ℓ n) (δ n) (c n))
            (driftObservation (G n) (ℓ n) (δ n) (c n))
            (divergenceObservation (G n) (ℓ n) (δ n) (c n)) Φ z +
            axialPairing (meanVelocity (G n)) (ℓ n) (δ n) (c n) Φ z) -
            (∫ z, swirlPairing (meanVelocity (G n)) (ℓ n) (δ n) (c n) Φ z) := by
          rw [hsplit]
          exact integral_sub ((hp n).add (hax n)) (hsw n)
        _ = _ := by rw [integral_add (hp n) (hax n)]
    rw [hInt] at hn
    simp_rw [mul_comm (Φ _)] at hn
    linarith
  have hlim := (hforce0.neg.sub hax0).add hsw0
  simp only [neg_zero, sub_zero, add_zero] at hlim
  exact (tendsto_congr' he).mpr hlim

/-- The complete finite-axis scalar residual tends to zero on EVERY
compact smooth test, including tests crossing the axis. It is derived
from the original local unforced fluid and the SAME exhausting family.
The equation retains radial diffusion and the actual nonzero trace. -/
theorem through_axis_residual_of_actual_extensions {u : VelocityField} {p : PressureField}
    {G : ℕ → VelocityField} {Ω : ℕ → Set SpaceTime}
    {ℓ c : ℕ → ℝ} {r M C h ε b : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r))
    (hp : ∀ s ∈ Ioo (-(r ^ 2)) 0,
      ContDiffOn ℝ 1 (fun y : Space => p (s, y)) (ball (0 : Space) r))
    (heq : ∀ s ∈ Ioo (-(r ^ 2)) 0, ∀ y ∈ ball (0 : Space) r,
      navierStokesResidual u p s y = 0)
    (hE : ∀ᵐ q ∂volume.restrict (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r),
      weightedDefect u q ≤ ε) (hε : 0 ≤ ε)
    (hbound : ∀ q : ProfilePoint,
      (q.1, pack q.2.1 0 q.2.2) ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r →
      0 ≤ q.2.1 → ∀ i : Fin 3,
      |component (meanVelocity u) i q| ≤ C * (-q.1) ^ (-componentWeight h i) ∧
      (∀ j : Fin 2, |CIVPartialDiffusion.directional (spaceDirection j) (component (meanVelocity u) i) q| ≤
        C * (-q.1) ^ (-(componentWeight h i + spaceWeight h j / 2))) ∧
      (∀ j k : Fin 2, |CIVPartialDiffusion.directional (spaceDirection j)
        (CIVPartialDiffusion.directional (spaceDirection k) (component (meanVelocity u) i)) q| ≤
        C * (-q.1) ^ (-(componentWeight h i + spaceWeight h j / 2 + spaceWeight h k / 2))))
    (hℓ : ∀ n, 0 < ℓ n) (hℓ0 : Tendsto ℓ atTop (𝓝 0))
    (hh : 0 < h) (hhhalf : h < 1 / 2) (hmargin : M < r)
    (hc : ∀ᶠ n in atTop, |c n| ≤ M) (hC : 0 ≤ C) (hb : 0 < b)
    (hdiv : ∀ z ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r, spatialDivergence u z.1 z.2 = 0)
    (hdata : ∀ n, ContDiff ℝ ∞ (G n) ∧ IsOpen (Ω n) ∧
      Ω n ⊆ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r ∧
      (∀ z ∈ Ω n, ∀ θ, (z.1, SwirlBudget.rot θ z.2) ∈ Ω n) ∧ EqOn u (G n) (Ω n) ∧
      ((ℓ n) ^ 4 < r ^ 2 / 2 →
        Icc (-(r ^ 2) / 2) (-((ℓ n) ^ 4)) ×ˢ closedBall (0 : Space) ((M + r) / 2) ⊆ Ω n))
    (hcover : ∀ T L a : ℝ, 0 < a → ∀ᶠ n in atTop,
      ∀ t ∈ Icc (-T) (-a), ∀ x ∈ box L,
        ((ℓ n) ^ 2 * t, physicalSample (ℓ n) ((ℓ n) ^ (2 * h)) (c n) x) ∈ Ω n)
    {T L : ℝ} {Φ : Point → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ)
    (hs : ∀ z ∈ tsupport Φ, z.1 ∈ Icc (-T) (-b) ∧ (‖z.2.1‖, z.2.2) ∈ box L) :
    (∀ n, Integrable (pairing (scalarObservation (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (c n))
      (driftObservation (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (c n))
      (divergenceObservation (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (c n)) Φ) volume) ∧
    Tendsto (fun n => ∫ z, pairing (scalarObservation (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (c n))
      (driftObservation (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (c n))
      (divergenceObservation (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (c n)) Φ z) atTop (𝓝 0) := by
  let δ : ℕ → ℝ := fun n => (ℓ n) ^ (2 * h)
  have hδ : ∀ n, 0 < δ n := fun n => Real.rpow_pos_of_pos (hℓ n) _
  have hscales := CIVOriginalRescaling.anisotropic_scales_tendsto_zero hℓ hℓ0 hh hhhalf
  have hG : ∀ n, ContDiff ℝ ∞ (G n) := fun n => (hdata n).1
  have hmatch : ∀ S R a : ℝ, 0 < a → ∀ᶠ n in atTop,
      ∀ t ∈ Icc (-S) (-a), ∀ x ∈ box R,
      meanVelocity u =ᶠ[𝓝 ((ℓ n) ^ 2 * t, physicalSample (ℓ n) (δ n) (c n) x)] meanVelocity (G n) := by
    intro S R a ha
    filter_upwards [hcover S R a ha] with n hn t ht x hx
    exact (mean_force_germs_of_extension (hdata n).2.1 (hdata n).2.2.2.1
      (hdata n).2.2.2.2.1 (hn t ht x hx)).2.1
  obtain ⟨D, _hD, hnear⟩ := near_axis_bound_of_actual_mean_germs hu hG hbound hℓ hℓ0 hh hhhalf
    hmargin hc hC hmatch hb hΦ hΦc hs
  have hoff (η : ℝ) (hη : 0 < η) : Tendsto
      (fun n => ∫ z, pairing (scalarObservation (G n) (ℓ n) (δ n) (c n))
        (driftObservation (G n) (ℓ n) (δ n) (c n))
        (divergenceObservation (G n) (ℓ n) (δ n) (c n)) (offTest η Φ) z) atTop (𝓝 0) := by
    have hΨ := offTest_smooth hΦ η
    have hΨc := offTest_compact hΦc η
    have hS (z : Point) (hz : z ∈ tsupport (offTest η Φ)) :
        z.1 ∈ Icc (-T) (-b) ∧ (‖z.2.1‖, z.2.2) ∈ box L ∧ 0 < ‖z.2.1‖ := by
      have ht := tsupport_offTest hη Φ hz
      exact ⟨(hs z ht.1).1, (hs z ht.1).2, hη.trans_le ht.2⟩
    have hw := CIVPrelimitWeakEquation.weak_equation_and_force_limit_of_actual_extensions
      hu hp heq hdiv hE hε hdata hcover hℓ hδ hℓ0 hscales.1 hscales.2 hmargin hc hb hΨ hΨc hS
    have hsrc := CIVPrelimitScalarSources.source_limits_of_actual_mean_germs hG hu hp heq hE hε
      hbound hℓ hℓ0 hh hhhalf hmargin hc hC hb hmatch hΨ hΨc
      (fun z hz => ⟨(hS z hz).1, (hS z hz).2.1⟩)
    exact pairing_limit_of_weak_sources hG ℓ δ c hΨ hΨc hw.1 hsrc.1 hsrc.2.1
      hsrc.2.2.1 hsrc.2.2.2 hw.2.2
  exact pairing_tendsto_zero_of_cutoffs
    (fun n => scalarObservation_continuous (hG n) (ℓ n) (δ n) (c n))
    (fun n => driftObservation_continuous (hG n) (ℓ n) (δ n) (c n))
    (fun n => divergenceObservation_continuous (hG n) (ℓ n) (δ n) (c n)) hΦ hΦc
    (C := D) (hnear.mono fun n hn η hη hη1 => (hn η hη hη1).2) hoff

/-- One original-fluid representative family works for ALL compact
tests and all fixed negative-time cylinders. The family is constructed
before any test or axis cutoff is chosen. -/
theorem exists_original_scalar_residual_family {u : VelocityField} {p : PressureField}
    {ℓ c : ℕ → ℝ} {r M C h ε : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r))
    (hp : ∀ s ∈ Ioo (-(r ^ 2)) 0,
      ContDiffOn ℝ 1 (fun y : Space => p (s, y)) (ball (0 : Space) r))
    (heq : ∀ s ∈ Ioo (-(r ^ 2)) 0, ∀ y ∈ ball (0 : Space) r,
      navierStokesResidual u p s y = 0)
    (hE : ∀ᵐ q ∂volume.restrict (CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r),
      weightedDefect u q ≤ ε) (hε : 0 ≤ ε)
    (hbound : ∀ q : ProfilePoint,
      (q.1, pack q.2.1 0 q.2.2) ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r →
      0 ≤ q.2.1 → ∀ i : Fin 3,
      |component (meanVelocity u) i q| ≤ C * (-q.1) ^ (-componentWeight h i) ∧
      (∀ j : Fin 2, |CIVPartialDiffusion.directional (spaceDirection j) (component (meanVelocity u) i) q| ≤
        C * (-q.1) ^ (-(componentWeight h i + spaceWeight h j / 2))) ∧
      (∀ j k : Fin 2, |CIVPartialDiffusion.directional (spaceDirection j)
        (CIVPartialDiffusion.directional (spaceDirection k) (component (meanVelocity u) i)) q| ≤
        C * (-q.1) ^ (-(componentWeight h i + spaceWeight h j / 2 + spaceWeight h k / 2))))
    (hℓ : ∀ n, 0 < ℓ n) (hℓ0 : Tendsto ℓ atTop (𝓝 0))
    (hh : 0 < h) (hhhalf : h < 1 / 2) (hmargin : M < r)
    (hc : ∀ᶠ n in atTop, |c n| ≤ M) (hC : 0 ≤ C)
    (hdiv : ∀ z ∈ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r, spatialDivergence u z.1 z.2 = 0) :
    ∃ (G : ℕ → VelocityField) (Ω : ℕ → Set SpaceTime),
      (∀ n, ContDiff ℝ ∞ (G n) ∧ IsOpen (Ω n) ∧
        Ω n ⊆ CIVLocalCutoff.cylinder (-(r ^ 2)) 0 r ∧
        (∀ z ∈ Ω n, ∀ θ, (z.1, SwirlBudget.rot θ z.2) ∈ Ω n) ∧ EqOn u (G n) (Ω n) ∧
        ((ℓ n) ^ 4 < r ^ 2 / 2 →
          Icc (-(r ^ 2) / 2) (-((ℓ n) ^ 4)) ×ˢ closedBall (0 : Space) ((M + r) / 2) ⊆ Ω n)) ∧
      (∀ T L a : ℝ, 0 < a → ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) (-a), ∀ x ∈ box L,
        ((ℓ n) ^ 2 * t, physicalSample (ℓ n) ((ℓ n) ^ (2 * h)) (c n) x) ∈ Ω n) ∧
      ∀ T L b : ℝ, 0 < b → ∀ Φ : Point → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
        (∀ z ∈ tsupport Φ, z.1 ∈ Icc (-T) (-b) ∧ (‖z.2.1‖, z.2.2) ∈ box L) →
        (∀ n, Integrable (pairing (scalarObservation (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (c n))
          (driftObservation (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (c n))
          (divergenceObservation (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (c n)) Φ) volume) ∧
        Tendsto (fun n => ∫ z, pairing (scalarObservation (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (c n))
          (driftObservation (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (c n))
          (divergenceObservation (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (c n)) Φ z) atTop (𝓝 0) := by
  have hμ0 := (CIVOriginalRescaling.anisotropic_scales_tendsto_zero hℓ hℓ0 hh hhhalf).2
  obtain ⟨G, Ω, hdata, hcover⟩ := exists_exhausting_extensions hu hℓ hℓ0 hμ0 hmargin hc
  refine ⟨G, Ω, hdata, hcover, ?_⟩
  intro T L b hb Φ hΦ hΦc hs
  exact through_axis_residual_of_actual_extensions hu hp heq hE hε hbound hℓ hℓ0 hh hhhalf
    hmargin hc hC hb hdiv hdata hcover hΦ hΦc hs

end Mettapedia.FluidDynamics.NavierStokes.CIVOriginalScalarResidual
