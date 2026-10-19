import MettapediaNS.CIVActualLiftBounds
import MettapediaNS.CIVOriginalCirculation

/-!
# Actual axial and swirl source limits from the original fluid

The original unforced velocity, pressure, full mean C2 geometry and exact
weighted defect give vanishing of both complete compact source pairings
for the SAME supplied representative family. The circulation conclusion
for the original mean is transported by actual neighbourhood agreement;
no new family or independent scalar history replaces those witnesses.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVPrelimitScalarSources

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (ProfilePoint)
open _root_.NavierStokes.AxisymmetricResidual (pack)
open CIVCirculation CIVCirculationComparison CIVComponentRescaling CIVPartialDiffusion CIVPotentialLift
open CIVRawPotentialVorticity CIVRawScalarSources CIVRawCirculationRescaling
open CIVAngularEquation CIVPrelimitComponentBounds CIVActualLiftBounds
open scoped Topology ContDiff NNReal

theorem axialPairing_zero {Φ : ℝ × LiftSpace → ℝ} {z : ℝ × LiftSpace}
    (hz : z ∉ tsupport Φ) (v : VelocityField) (ℓ δ c : ℝ) :
    axialPairing v ℓ δ c Φ z = 0 := by
  have hderiv : z ∉ tsupport (directional (0, axialDirection) Φ) :=
    fun h => hz (tsupport_fderiv_apply_subset ℝ (0, axialDirection) h)
  simp only [axialPairing, directional, fderiv_of_notMem_tsupport ℝ hderiv,
    _root_.zero_apply, mul_zero]

theorem swirlPairing_zero {Φ : ℝ × LiftSpace → ℝ} {z : ℝ × LiftSpace}
    (hz : z ∉ tsupport Φ) (v : VelocityField) (ℓ δ c : ℝ) :
    swirlPairing v ℓ δ c Φ z = 0 := by
  simp only [swirlPairing, directional, fderiv_of_notMem_tsupport ℝ hz, _root_.zero_apply, mul_zero]

private theorem time_power_le {t b γ : ℝ} (hb : 0 < b) (ht : t ≤ -b) (hγ : 0 ≤ γ) :
    (-t) ^ (-γ) ≤ b ^ (-γ) :=
  Real.rpow_le_rpow_of_nonpos hb (by linarith) (neg_nonpos.mpr hγ)

/-- Both full compact source pairings vanish, including tests crossing
the axis. Constants retain only the original geometry and finite defect. -/
theorem source_limits_of_actual_mean_germs {u : VelocityField} {p : PressureField}
    {G : ℕ → VelocityField} (hG : ∀ n, ContDiff ℝ ∞ (G n))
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
    (hmatch : ∀ T L a : ℝ, 0 < a → ∀ᶠ n in atTop,
      ∀ t ∈ Icc (-T) (-a), ∀ x ∈ box L,
      meanVelocity u =ᶠ[𝓝 ((ℓ n) ^ 2 * t,
        physicalSample (ℓ n) ((ℓ n) ^ (2 * h)) (c n) x)] meanVelocity (G n))
    {T L : ℝ} {Φ : ℝ × LiftSpace → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ)
    (hs : ∀ z ∈ tsupport Φ, z.1 ∈ Icc (-T) (-b) ∧ (‖z.2.1‖, z.2.2) ∈ box L) :
    (∀ n, Integrable (axialPairing (meanVelocity (G n)) (ℓ n) ((ℓ n) ^ (2 * h)) (c n) Φ) volume) ∧
    (∀ n, Integrable (swirlPairing (meanVelocity (G n)) (ℓ n) ((ℓ n) ^ (2 * h)) (c n) Φ) volume) ∧
    Tendsto (fun n => ∫ z, axialPairing (meanVelocity (G n)) (ℓ n) ((ℓ n) ^ (2 * h)) (c n) Φ z)
      atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ z, swirlPairing (meanVelocity (G n)) (ℓ n) ((ℓ n) ^ (2 * h)) (c n) Φ z)
      atTop (𝓝 0) := by
  let δ : ℕ → ℝ := fun n => (ℓ n) ^ (2 * h)
  have hδ0 := (CIVOriginalRescaling.anisotropic_scales_tendsto_zero hℓ hℓ0 hh hhhalf).1
  have hcoeff := bounds_of_actual_mean_germs hu hG hbound hℓ hℓ0 hh hhhalf hmargin hc hC hmatch T L b hb
  let Mq : ℝ≥0 := (coefficientBound C h b).toNNReal
  have hq : ∀ᶠ n in atTop, ∀ z ∈ tsupport Φ,
      |rawLift (normalizedPotential (meanVelocity (G n)) (ℓ n) (δ n) (c n)) z| ≤ Mq := by
    filter_upwards [hcoeff] with n hn z hz
    exact (hn z (hs z hz).1 (hs z hz).2).1.trans (Real.le_coe_toNNReal _)
  have hax := axial_pairing_tendsto_zero hG ℓ δ c hδ0 hΦc.isCompact Mq hq hΦ
  let S := C * b ^ (-(1 + h))
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hcomp := component_bounds_of_actual_mean_germs hu hbound hℓ hℓ0 hh hhhalf hmargin hc hmatch T L b hb
  have hderiv : ∀ᶠ n in atTop, ∀ z ∈ tsupport Φ, ∀ ρ ∈ Icc 0 L,
      |directional (spaceDirection 0)
        (scaled (ℓ n) (δ n) (c n) (ℓ n * δ n) (component (meanVelocity (G n)) 1))
          (z.1, (ρ, z.2.2))| ≤ S := by
    filter_upwards [hcomp] with n hn z hz ρ hρ
    have ha := (hn z.1 (hs z hz).1 (ρ, z.2.2) ⟨hρ, (hs z hz).2.2⟩ 1).2.1 0
    rw [component_amplitude (hℓ n) h 1] at ha
    have hw : componentWeight h 1 + spaceWeight h 0 / 2 = 1 + h := by
      norm_num [componentWeight, spaceWeight]
      ring
    rw [hw] at ha
    simp only [show (1 : Fin 3) ≠ 0 by decide, ite_false] at ha
    exact ha.trans (mul_le_mul_of_nonneg_left (time_power_le hb (hs z hz).1.2 (by linarith)) hC)
  have hcirc (z : ℝ × LiftSpace) (hz : z ∈ tsupport Φ) :
      Tendsto (fun n => normalizedCirculation (meanVelocity (G n))
        (ℓ n) (δ n) (c n) (z.1, (‖z.2.1‖, z.2.2))) atTop (𝓝 0) := by
    have ho := CIVOriginalCirculation.original_mean_circulation_tendsto_zero hu hp heq hE hε
      hbound hℓ hℓ0 hh hhhalf hmargin hc hC hb z.1 (hs z hz).1.2
      (‖z.2.1‖, z.2.2) (norm_nonneg _)
    have he : (fun n => normalizedCirculation (meanVelocity u) (ℓ n) (δ n) (c n)
        (z.1, (‖z.2.1‖, z.2.2))) =ᶠ[atTop]
        (fun n => normalizedCirculation (meanVelocity (G n)) (ℓ n) (δ n) (c n)
          (z.1, (‖z.2.1‖, z.2.2))) := by
      filter_upwards [hmatch T L b hb] with n hn
      have heqv := hn z.1 (hs z hz).1 (‖z.2.1‖, z.2.2) (hs z hz).2
      simp only [normalizedCirculation_eq, scaled_component_eq]
      rw [heqv.eq_of_nhds]
    exact (tendsto_congr' he).mp ho
  have hsw := swirl_pairing_tendsto_zero hG ℓ δ c hℓ hΦc.isCompact hS
    (fun z hz => (hs z hz).2.1.2) hderiv hcirc hΦ
  have haxeq (n : ℕ) :
      (∫ z in tsupport Φ, axialPairing (meanVelocity (G n)) (ℓ n) (δ n) (c n) Φ z) =
        ∫ z, axialPairing (meanVelocity (G n)) (ℓ n) (δ n) (c n) Φ z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => axialPairing_zero hz _ _ _ _)
  have hsweq (n : ℕ) :
      (∫ z in tsupport Φ, swirlPairing (meanVelocity (G n)) (ℓ n) (δ n) (c n) Φ z) =
        ∫ z, swirlPairing (meanVelocity (G n)) (ℓ n) (δ n) (c n) Φ z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => swirlPairing_zero hz _ _ _ _)
  refine ⟨fun n => (hax.1 n).integrable_of_forall_notMem_eq_zero
      (fun z hz => axialPairing_zero hz _ _ _ _),
    fun n => (hsw.1 n).integrable_of_forall_notMem_eq_zero (fun z hz => swirlPairing_zero hz _ _ _ _), ?_, ?_⟩
  · simpa only [haxeq] using hax.2
  · simpa only [hsweq] using hsw.2

end Mettapedia.FluidDynamics.NavierStokes.CIVPrelimitScalarSources
