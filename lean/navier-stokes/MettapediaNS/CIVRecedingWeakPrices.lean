import MettapediaNS.CIVRecedingPrices

/-!
# Vanishing-error prices in ordinary meridional measure

The principal equation retains time, transport and radial diffusion.
The exact prelimit error contains axial diffusion, curvature, swirl and
the two components of the actual internal force. Its compact-test price
uses only C2 velocity bounds and force amplitudes on that test's support.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRecedingWeakPrices

open Set Filter Function MeasureTheory
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open CIVCirculation CIVComponentRescaling CIVPartialDiffusion CIVRawPotentialVorticity
open CIVAngularEquation CIVAngularSmooth CIVRawScalarSources CIVRawCurlForce
open CIVRecedingEquation CIVRecedingWeakEquation CIVRecedingGeometry CIVRecedingActual
open CIVRecedingPrices CIVActualScalarLipschitz CIVRawCirculationRescaling
open scoped Topology ContDiff

private abbrev dt : ProfilePoint := (1, (0, 0))
private abbrev dr : ProfilePoint := spaceDirection 0
private abbrev dz : ProfilePoint := spaceDirection 1

def principalIntegrand (g : VelocityField) (ℓ δ a c : ℝ) (φ : Profile) : Profile := fun p =>
  actualScalar g ℓ δ a c p * (directional dt φ p + directional dr (directional dr φ) p) +
    (translatedComponent g ℓ δ a c 0 p * actualScalar g ℓ δ a c p) * directional dr φ p +
    (translatedComponent g ℓ δ a c 2 p * actualScalar g ℓ δ a c p) * directional dz φ p

def errorIntegrand (g : VelocityField) (ℓ δ a c : ℝ) (φ : Profile) : Profile := fun p =>
  δ ^ 2 * (actualScalar g ℓ δ a c p * directional dz (directional dz φ) p) -
    curvatureFlux g ℓ δ a c p * directional dr φ p -
    swirlFlux g ℓ δ a c p * directional dz φ p -
    δ ^ 2 * (radialForceFlux g ℓ δ a c p * directional dz φ p) +
    axialForceFlux g ℓ δ a c p * directional dr φ p

def radialTestCost (φ : Profile) : ℝ := ∫ p, |directional dr φ p|
def axialTestCost (φ : Profile) : ℝ := ∫ p, |directional dz φ p|
def axialSecondTestCost (φ : Profile) : ℝ := ∫ p, |directional dz (directional dz φ) p|

def testPrice (δ a C b ε L : ℝ) (φ : Profile) : ℝ :=
  δ ^ 2 * (2 * jetConstant C b * axialSecondTestCost φ) +
    (2 * jetConstant C b / (a - L)) * radialTestCost φ +
    ((jetConstant C b) ^ 2 / (a - L)) * axialTestCost φ +
    δ ^ 2 * ((ε ^ 2 / (b * Real.sqrt b)) * axialTestCost φ) +
    (δ * (ε ^ 2 / (b * Real.sqrt b))) * radialTestCost φ

theorem testPrice_tendsto_zero {δ a : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (ha : Tendsto a atTop atTop)
    (C b ε L : ℝ) (φ : Profile) :
    Tendsto (fun n => testPrice (δ n) (a n) C b ε L φ) atTop (𝓝 0) := by
  have hden : Tendsto (fun n => a n - L) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-L) ha
  have hq := hden.const_div_atTop (2 * jetConstant C b)
  have hs := hden.const_div_atTop ((jetConstant C b) ^ 2)
  have hd : Tendsto (fun n => δ n ^ 2) atTop (𝓝 0) := by simpa using hδ.pow 2
  have hp := ((((hd.mul_const (2 * jetConstant C b * axialSecondTestCost φ)).add
    (hq.mul_const (radialTestCost φ))).add (hs.mul_const (axialTestCost φ))).add
      (hd.mul_const ((ε ^ 2 / (b * Real.sqrt b)) * axialTestCost φ))).add
        ((hδ.mul_const (ε ^ 2 / (b * Real.sqrt b))).mul_const (radialTestCost φ))
  simpa only [testPrice, zero_mul, zero_add] using hp

/-- The principal equation is partially diffusive. This is an exact
prelimit decomposition, not an identification with ancient NS. -/
theorem integrand_decomposition (g : VelocityField) (ℓ δ a c : ℝ) (φ : Profile) (p : ProfilePoint) :
    weakDensityIntegrand δ (actualScalar g ℓ δ a c) (actualRadialFlux g ℓ δ a c)
      (actualAxialFlux g ℓ δ a c) φ p =
        principalIntegrand g ℓ δ a c φ p + errorIntegrand g ℓ δ a c φ p := by
  rw [weakDensityIntegrand, (actual_fluxes_eq g ℓ δ a c p).1, (actual_fluxes_eq g ℓ δ a c p).2]
  unfold principalIntegrand errorIntegrand
  ring

private theorem fields_continuous {g : VelocityField} (hg : ContDiff ℝ ∞ g)
    {ℓ δ a c : ℝ} (hℓ : ℓ ≠ 0) :
    Continuous (actualScalar g ℓ δ a c) ∧ Continuous (curvatureFlux g ℓ δ a c) ∧
      Continuous (swirlFlux g ℓ δ a c) ∧ Continuous (radialForceFlux g ℓ δ a c) ∧
      Continuous (axialForceFlux g ℓ δ a c) := by
  have hv := meanVelocity_contDiff hg
  have hrot : ∀ p : SpaceTime, ∀ θ, meanVelocity g (p.1, SwirlBudget.rot θ p.2) =
      SwirlBudget.rot θ (meanVelocity g p) := by
    intro p θ
    exact AveragedSwirl.meanVel_rot (hg.continuous.comp (continuous_const.prodMk continuous_id)) θ p.2
  have hQ := normalizedPotential_smooth hv hrot ℓ δ c
  have hA := swirlCoefficient_smooth (δ := δ) (c := c) hv hrot hℓ
  have hF := CIVActualCurlForceLimit.internalForce_smooth hg
  have hFr := CIVActualCurlForceLimit.internalForce_equivariant hg
  exact ⟨(translate_smooth (radiusProduct_smooth hQ) a).continuous,
    (translate_smooth hQ a).continuous,
    (translate_smooth (radiusProduct_smooth (hA.pow 2)) a).continuous,
    (translate_smooth (radiusProduct_smooth (scaled_smooth
      (CIVActualPotentialEquation.radialCoefficient_smooth hF hFr) _ _ _ _)) a).continuous,
    (translate_smooth (scaled_smooth (CIVMeridianProfiles.component_smooth hF 2) _ _ _ _) a).continuous⟩

private theorem compact_pairing_price {f ψ : Profile}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) {K : ℝ}
    (hb : ∀ p ∈ tsupport ψ, |f p| ≤ K) :
    |∫ p, f p * ψ p| ≤ K * ∫ p, |ψ p| := by
  have hi : Integrable (fun p => K * |ψ p|) :=
    (hψ.continuous.abs.integrable_of_hasCompactSupport hc.abs).const_mul K
  calc
    _ ≤ ∫ p, |f p * ψ p| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun p => f p * ψ p)
    _ ≤ ∫ p, K * |ψ p| := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hi
      exact Eventually.of_forall fun p => by
        change |f p * ψ p| ≤ K * |ψ p|
        by_cases hp : p ∈ tsupport ψ
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hb p hp) (abs_nonneg _)
        · simp only [image_eq_zero_of_notMem_tsupport hp, mul_zero, abs_zero, le_refl]
    _ = _ := integral_const_mul _ _

private theorem paired_integrable {f ψ : Profile} (hf : Continuous f)
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) : Integrable (fun p => f p * ψ p) :=
  (hf.mul hψ.continuous).integrable_of_hasCompactSupport hc.mul_left

private theorem abs_five_le (A B C D E : ℝ) :
    |A - B - C - D + E| ≤ |A| + |B| + |C| + |D| + |E| :=
  (abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)) le_rfl)

private theorem integrands_integrable {g : VelocityField} (hg : ContDiff ℝ ∞ g)
    {ℓ δ a c : ℝ} (hℓ : ℓ ≠ 0) {φ : Profile}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (principalIntegrand g ℓ δ a c φ) ∧ Integrable (errorIntegrand g ℓ δ a c φ) := by
  obtain ⟨hΘ, hQ, hS, hR, hZ⟩ := fields_continuous hg hℓ
  have hV := (translatedComponent_smooth hg ℓ δ a c 0).continuous
  have hW := (translatedComponent_smooth hg ℓ δ a c 2).continuous
  have hT := paired_integrable hΘ (directional_smooth hφ dt) (directional_compact hc dt)
  have hRR := paired_integrable hΘ (directional_smooth (directional_smooth hφ dr) dr)
    (directional_compact (directional_compact hc dr) dr)
  have hZZ := paired_integrable hΘ (directional_smooth (directional_smooth hφ dz) dz)
    (directional_compact (directional_compact hc dz) dz)
  have hVR := paired_integrable (hV.mul hΘ) (directional_smooth hφ dr) (directional_compact hc dr)
  have hWZ := paired_integrable (hW.mul hΘ) (directional_smooth hφ dz) (directional_compact hc dz)
  have hQR := paired_integrable hQ (directional_smooth hφ dr) (directional_compact hc dr)
  have hSZ := paired_integrable hS (directional_smooth hφ dz) (directional_compact hc dz)
  have hRZ := paired_integrable hR (directional_smooth hφ dz) (directional_compact hc dz)
  have hZR := paired_integrable hZ (directional_smooth hφ dr) (directional_compact hc dr)
  refine ⟨?_, (((hZZ.const_mul (δ ^ 2)).sub hQR).sub hSZ).sub (hRZ.const_mul (δ ^ 2)) |>.add hZR⟩
  have he : principalIntegrand g ℓ δ a c φ = fun p =>
      ((actualScalar g ℓ δ a c p * directional dt φ p +
        actualScalar g ℓ δ a c p * directional dr (directional dr φ) p) +
        (translatedComponent g ℓ δ a c 0 p * actualScalar g ℓ δ a c p) * directional dr φ p) +
        (translatedComponent g ℓ δ a c 2 p * actualScalar g ℓ δ a c p) * directional dz φ p := by
    funext p
    unfold principalIntegrand
    ring
  rw [he]
  exact ((hT.add hRR).add hVR).add hWZ

/-- All errors have explicit vanishing factors on each fixed compact
test. The internal force enters only through the original defect price. -/
theorem principal_pairing_price_of_source
    {u g : VelocityField} (hg : ContDiff ℝ ∞ g) {ℓ a c r C h b ε L : ℝ}
    (hℓ : 0 < ℓ) (hδ : (ℓ ^ (2 * h)) ^ 2 ≤ 1) (hL : L < a)
    {φ : Profile} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hdata : ∀ p ∈ tsupport φ,
      p.2 ∈ window L ∧ SampleData u g ℓ (ℓ ^ (2 * h)) a c r C h b ε p.1 p.2)
    (heq : (∫ p, weakDensityIntegrand (ℓ ^ (2 * h))
      (actualScalar g ℓ (ℓ ^ (2 * h)) a c) (actualRadialFlux g ℓ (ℓ ^ (2 * h)) a c)
      (actualAxialFlux g ℓ (ℓ ^ (2 * h)) a c) φ p) = 0) :
    |∫ p, principalIntegrand g ℓ (ℓ ^ (2 * h)) a c φ p| ≤
      testPrice (ℓ ^ (2 * h)) a C b ε L φ := by
  unfold testPrice
  let δ := ℓ ^ (2 * h)
  obtain ⟨hΘ, hQ, hS, hR, hZ⟩ := fields_continuous (δ := δ) (a := a) (c := c) hg hℓ.ne'
  have hs (v : ProfilePoint) : tsupport (directional v φ) ⊆ tsupport φ :=
    tsupport_fderiv_apply_subset ℝ v
  have hsZZ : tsupport (directional dz (directional dz φ)) ⊆ tsupport φ :=
    (tsupport_fderiv_apply_subset ℝ dz).trans (hs dz)
  have pΘ := compact_pairing_price (directional_smooth (directional_smooth hφ dz) dz)
    (directional_compact (directional_compact hc dz) dz)
    (fun p hp => (scalar_first_jet_of_source hg hℓ hδ (hdata p (hsZZ hp)).2).1)
  have pQ := compact_pairing_price (directional_smooth hφ dr) (directional_compact hc dr)
    (fun p hp => curvature_price_of_source hg hℓ hδ hL
      (hdata p (hs dr hp)).1 (hdata p (hs dr hp)).2)
  have pS := compact_pairing_price (directional_smooth hφ dz) (directional_compact hc dz)
    (fun p hp => swirl_price_of_source hℓ hL
      (hdata p (hs dz hp)).1 (hdata p (hs dz hp)).2)
  have pR := compact_pairing_price (directional_smooth hφ dz) (directional_compact hc dz)
    (fun p hp => (force_prices_of_source hg hℓ.le (Real.rpow_nonneg hℓ.le _)
      (hdata p (hs dz hp)).2).1)
  have pZ := compact_pairing_price (directional_smooth hφ dr) (directional_compact hc dr)
    (fun p hp => (force_prices_of_source hg hℓ.le (Real.rpow_nonneg hℓ.le _)
      (hdata p (hs dr hp)).2).2)
  have hZZ := paired_integrable hΘ (directional_smooth (directional_smooth hφ dz) dz)
    (directional_compact (directional_compact hc dz) dz)
  have hQR := paired_integrable hQ (directional_smooth hφ dr) (directional_compact hc dr)
  have hSZ := paired_integrable hS (directional_smooth hφ dz) (directional_compact hc dz)
  have hRZ := paired_integrable hR (directional_smooth hφ dz) (directional_compact hc dz)
  have hZR := paired_integrable hZ (directional_smooth hφ dr) (directional_compact hc dr)
  have hi := integrands_integrable (δ := δ) (a := a) (c := c) hg hℓ.ne' hφ hc
  have he : (∫ p, principalIntegrand g ℓ δ a c φ p) = -(∫ p, errorIntegrand g ℓ δ a c φ p) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← integral_add hi.1 hi.2]
    simpa only [← integrand_decomposition] using heq
  rw [he, abs_neg]
  have he' : (∫ p, errorIntegrand g ℓ δ a c φ p) =
      δ ^ 2 * (∫ p, actualScalar g ℓ δ a c p * directional dz (directional dz φ) p) -
        (∫ p, curvatureFlux g ℓ δ a c p * directional dr φ p) -
        (∫ p, swirlFlux g ℓ δ a c p * directional dz φ p) -
        δ ^ 2 * (∫ p, radialForceFlux g ℓ δ a c p * directional dz φ p) +
        (∫ p, axialForceFlux g ℓ δ a c p * directional dr φ p) := by
    unfold errorIntegrand
    have hi0 := integral_add ((((hZZ.const_mul (δ ^ 2)).sub hQR).sub hSZ).sub
      (hRZ.const_mul (δ ^ 2))) hZR
    have hi1 := integral_sub (((hZZ.const_mul (δ ^ 2)).sub hQR).sub hSZ) (hRZ.const_mul (δ ^ 2))
    have hi2 := integral_sub ((hZZ.const_mul (δ ^ 2)).sub hQR) hSZ
    have hi3 := integral_sub (hZZ.const_mul (δ ^ 2)) hQR
    simp only [Pi.sub_apply] at hi0 hi1 hi2 hi3
    rw [hi0, hi1, hi2, hi3, integral_const_mul, integral_const_mul]
  rw [he']
  refine (abs_five_le _ _ _ _ _).trans ?_
  simp only [abs_mul, abs_of_nonneg (sq_nonneg δ)]
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left pΘ (sq_nonneg δ)) pQ) pS)
      (mul_le_mul_of_nonneg_left pR (sq_nonneg δ))) pZ

end Mettapedia.FluidDynamics.NavierStokes.CIVRecedingWeakPrices
