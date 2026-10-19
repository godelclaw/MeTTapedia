import MettapediaNS.CIVRecedingTimeControl
import MettapediaNS.CIVRecedingPrices
import MettapediaNS.CIVPrelimitContinuity

/-!
# Uniform time rates from actual translated fluxes

The same original mean C2 and internal-force amplitude bound all spatial
observation rates on fixed compact cylinders. Every term of the density
equation remains represented in its two genuine fluxes. Force derivatives
and scalar time derivatives have no uniform bound among the hypotheses.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRecedingObservations

open Set Filter Function MeasureTheory
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open CIVCirculation CIVComponentRescaling CIVPartialDiffusion CIVAngularEquation CIVAngularSmooth
open CIVRecedingEquation CIVRecedingGeometry CIVRecedingActual CIVRecedingPrices
open CIVRecedingTimeControl CIVActualScalarLipschitz
open scoped Topology ContDiff

private abbrev er : Plane := (1, 0)
private abbrev ez : Plane := (0, 1)

def rateDensity (ψ : Plane → ℝ) (M A B : ℝ) : Plane → ℝ := fun x =>
  M * (|directional er (directional er ψ) x| + |directional ez (directional ez ψ) x|) +
    A * |directional er ψ x| + B * |directional ez ψ x|

def observationCost (ψ : Plane → ℝ) (M A B : ℝ) : ℝ := ∫ x, rateDensity ψ M A B x

theorem observationCost_nonneg (ψ : Plane → ℝ) {M A B : ℝ}
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ observationCost ψ M A B := by
  apply integral_nonneg
  intro x
  unfold rateDensity
  positivity

private theorem rateDensity_integrable {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (M A B : ℝ) : Integrable (rateDensity ψ M A B) := by
  have iR := ((directional_smooth hψ er).continuous.abs).integrable_of_hasCompactSupport (μ := (volume : Measure Plane))
    (directional_compact hc er).abs
  have iZ := ((directional_smooth hψ ez).continuous.abs).integrable_of_hasCompactSupport (μ := (volume : Measure Plane))
    (directional_compact hc ez).abs
  have iRR := ((directional_smooth (directional_smooth hψ er) er).continuous.abs).integrable_of_hasCompactSupport (μ := (volume : Measure Plane))
    (directional_compact (directional_compact hc er) er).abs
  have iZZ := ((directional_smooth (directional_smooth hψ ez) ez).continuous.abs).integrable_of_hasCompactSupport (μ := (volume : Measure Plane))
    (directional_compact (directional_compact hc ez) ez).abs
  exact (((iRR.add iZZ).const_mul M).add (iR.const_mul A)).add (iZ.const_mul B)

private theorem second_zero {ψ : Plane → ℝ} {x : Plane} (hx : x ∉ tsupport ψ) (e : Plane) :
    directional e (directional e ψ) x = 0 := by
  have hn : x ∉ tsupport (directional e ψ) := fun h => hx (tsupport_fderiv_apply_subset ℝ e h)
  simp only [directional, fderiv_of_notMem_tsupport ℝ hn, zero_apply]

theorem spatialPairing_abs_le {Θ JR JZ : Profile} {ψ : Plane → ℝ}
    {M A B δ t : ℝ} (hM : 0 ≤ M) (hδ : δ ^ 2 ≤ 1)
    (hq : ∀ x ∈ tsupport ψ, |Θ (t, x)| ≤ M)
    (hr : ∀ x ∈ tsupport ψ, |JR (t, x)| ≤ A)
    (hz : ∀ x ∈ tsupport ψ, |JZ (t, x)| ≤ B) (x : Plane) :
    |spatialPairing δ Θ JR JZ ψ t x| ≤ rateDensity ψ M A B x := by
  by_cases hx : x ∈ tsupport ψ
  · have hd : |directional er (directional er ψ) x + δ ^ 2 * directional ez (directional ez ψ) x| ≤
        |directional er (directional er ψ) x| + |directional ez (directional ez ψ) x| := by
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_nonneg (sq_nonneg δ)]
      exact mul_le_of_le_one_left (abs_nonneg _) hδ
    have hq' : |Θ (t, x) * (directional er (directional er ψ) x +
        δ ^ 2 * directional ez (directional ez ψ) x)| ≤
        M * (|directional er (directional er ψ) x| + |directional ez (directional ez ψ) x|) := by
      rw [abs_mul]
      exact mul_le_mul (hq x hx) hd (abs_nonneg _) hM
    have hr' : |JR (t, x) * directional er ψ x| ≤ A * |directional er ψ x| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hr x hx) (abs_nonneg _)
    have hz' : |JZ (t, x) * directional ez ψ x| ≤ B * |directional ez ψ x| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hz x hx) (abs_nonneg _)
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hq' hr')) hz')
  · have hR := second_zero hx er
    have hZ := second_zero hx ez
    simp only [spatialPairing, rateDensity, hR, hZ]
    simp [directional, fderiv_of_notMem_tsupport ℝ hx]

theorem spatialPairing_integral_abs_le {Θ JR JZ : Profile} {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {M A B δ t : ℝ} (hM : 0 ≤ M) (hδ : δ ^ 2 ≤ 1)
    (hq : ∀ x ∈ tsupport ψ, |Θ (t, x)| ≤ M)
    (hr : ∀ x ∈ tsupport ψ, |JR (t, x)| ≤ A)
    (hz : ∀ x ∈ tsupport ψ, |JZ (t, x)| ≤ B) :
    |∫ x, spatialPairing δ Θ JR JZ ψ t x| ≤ observationCost ψ M A B := by
  calc
    _ ≤ ∫ x, |spatialPairing δ Θ JR JZ ψ t x| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun x => spatialPairing δ Θ JR JZ ψ t x)
    _ ≤ _ := integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      (rateDensity_integrable hψ hc M A B)
      (Eventually.of_forall (spatialPairing_abs_le hM hδ hq hr hz))

theorem density_observation_increment {Θ JR JZ : Profile}
    (hΘ : ContDiff ℝ ∞ Θ) (hJR : ContDiff ℝ ∞ JR) (hJZ : ContDiff ℝ ∞ JZ)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {J : Set ℝ} (hJ : Convex ℝ J) {M A B δ : ℝ} (hM : 0 ≤ M) (hδ : δ ^ 2 ≤ 1)
    (heq : ∀ t ∈ J, ∀ x ∈ tsupport ψ, densityResidual δ Θ JR JZ (t, x) = 0)
    (hq : ∀ t ∈ J, ∀ x ∈ tsupport ψ, |Θ (t, x)| ≤ M)
    (hr : ∀ t ∈ J, ∀ x ∈ tsupport ψ, |JR (t, x)| ≤ A)
    (hz : ∀ t ∈ J, ∀ x ∈ tsupport ψ, |JZ (t, x)| ≤ B)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    |(∫ x, ψ x * Θ (t, x)) - (∫ x, ψ x * Θ (s, x))| ≤
      observationCost ψ M A B * |t - s| := by
  have hd (a : ℝ) (ha : a ∈ J) := hasDerivAt_density_observation hΘ hJR hJZ hψ hc δ a (heq a ha)
  have hb (a : ℝ) (ha : a ∈ J) :
      ‖deriv (fun v => ∫ x, ψ x * Θ (v, x)) a‖ ≤ observationCost ψ M A B := by
    rw [(hd a ha).deriv]
    simpa only [Real.norm_eq_abs] using
      spatialPairing_integral_abs_le hψ hc hM hδ (hq a ha) (hr a ha) (hz a ha)
  simpa only [Real.norm_eq_abs] using hJ.norm_image_sub_le_of_norm_deriv_le
    (fun a ha => (hd a ha).differentiableAt) hb hs ht

/-- Every flux price is derived from the actual component jets and
the actual internally generated force on the same agreement domain. -/
theorem source_flux_bounds {u g : VelocityField} (hg : ContDiff ℝ ∞ g)
    {ℓ a c r C h b ε t L : ℝ} {x : Plane}
    (hℓ : 0 < ℓ) (hδ : (ℓ ^ (2 * h)) ^ 2 ≤ 1) (hC : 0 ≤ C) (hb : 0 < b)
    (hgap : 1 ≤ a - L) (hx : x ∈ window L)
    (D : SampleData u g ℓ (ℓ ^ (2 * h)) a c r C h b ε t x) :
    |actualRadialFlux g ℓ (ℓ ^ (2 * h)) a c (t, x)| ≤
      2 * (jetConstant C b) ^ 2 + 2 * jetConstant C b + ε ^ 2 / (b * Real.sqrt b) ∧
    |actualAxialFlux g ℓ (ℓ ^ (2 * h)) a c (t, x)| ≤
      3 * (jetConstant C b) ^ 2 + ε ^ 2 / (b * Real.sqrt b) := by
  let K := jetConstant C b
  let Kf := ε ^ 2 / (b * Real.sqrt b)
  have hK : 0 ≤ K := jetConstant_nonneg hC hb
  have hKf : 0 ≤ Kf := by dsimp [Kf]; positivity
  have hL : L < a := by linarith
  have hd1 : ℓ ^ (2 * h) ≤ 1 := by nlinarith [sq_nonneg (ℓ ^ (2 * h) - 1)]
  have hΘ := (scalar_first_jet_of_source hg hℓ hδ D).1
  have hV := (component_jet_of_source hℓ D 0).1
  have hW := (component_jet_of_source hℓ D 2).1
  have hQ : |curvatureFlux g ℓ (ℓ ^ (2 * h)) a c (t, x)| ≤ 2 * K :=
    (curvature_price_of_source hg hℓ hδ hL hx D).trans (div_le_self (by positivity) hgap)
  have hS : |swirlFlux g ℓ (ℓ ^ (2 * h)) a c (t, x)| ≤ K ^ 2 :=
    (swirl_price_of_source hℓ hL hx D).trans (div_le_self (sq_nonneg K) hgap)
  have hF := force_prices_of_source hg hℓ.le (Real.rpow_nonneg hℓ.le _) D
  have hZ : |axialForceFlux g ℓ (ℓ ^ (2 * h)) a c (t, x)| ≤ Kf :=
    hF.2.trans (mul_le_of_le_one_left hKf hd1)
  have hR : (ℓ ^ (2 * h)) ^ 2 * |radialForceFlux g ℓ (ℓ ^ (2 * h)) a c (t, x)| ≤ Kf :=
    (mul_le_mul_of_nonneg_left hF.1 (sq_nonneg _)).trans (mul_le_of_le_one_left hKf hδ)
  have hprod (i : Fin 3) (hv : |translatedComponent g ℓ (ℓ ^ (2 * h)) a c i (t, x)| ≤ K) :
      |translatedComponent g ℓ (ℓ ^ (2 * h)) a c i (t, x) *
        actualScalar g ℓ (ℓ ^ (2 * h)) a c (t, x)| ≤ 2 * K ^ 2 := by
    rw [abs_mul]
    exact (mul_le_mul hv hΘ (abs_nonneg _) hK).trans_eq (by ring)
  obtain ⟨heR, heZ⟩ := actual_fluxes_eq g ℓ (ℓ ^ (2 * h)) a c (t, x)
  rw [heR, heZ]
  refine ⟨?_, ?_⟩
  · exact (abs_add_le _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add (hprod 0 hV) hQ)) hZ)
  · have hh := (abs_sub _ ((ℓ ^ (2 * h)) ^ 2 * radialForceFlux g ℓ (ℓ ^ (2 * h)) a c (t, x))).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add (hprod 2 hW) hS)) le_rfl)
    rw [abs_mul, abs_of_nonneg (sq_nonneg (ℓ ^ (2 * h)))] at hh
    exact hh.trans (by linarith)

def sourceObservationCost (ψ : Plane → ℝ) (C b ε : ℝ) : ℝ :=
  observationCost ψ (2 * jetConstant C b)
    (2 * (jetConstant C b) ^ 2 + 2 * jetConstant C b + ε ^ 2 / (b * Real.sqrt b))
    (3 * (jetConstant C b) ^ 2 + ε ^ 2 / (b * Real.sqrt b))

theorem sourceObservationCost_nonneg (ψ : Plane → ℝ) {C b ε : ℝ}
    (hC : 0 ≤ C) (hb : 0 < b) : 0 ≤ sourceObservationCost ψ C b ε := by
  have hK := jetConstant_nonneg hC hb
  have hF : 0 ≤ ε ^ 2 / (b * Real.sqrt b) := by positivity
  exact observationCost_nonneg ψ (by positivity) (by positivity) (by positivity)

/-- The actual original-fluid source pays observation increments on
a closed time interval, including both endpoints. -/
theorem actual_observation_increment {u g : VelocityField} (hg : ContDiff ℝ ∞ g)
    {ℓ a c r C h b ε L : ℝ} {J : Set ℝ}
    (hℓ : 0 < ℓ) (hδ : (ℓ ^ (2 * h)) ^ 2 ≤ 1) (hC : 0 ≤ C) (hb : 0 < b)
    (hgap : 1 ≤ a - L) (hJ : Convex ℝ J)
    (hdata : ∀ t ∈ J, ∀ x ∈ window L,
      SampleData u g ℓ (ℓ ^ (2 * h)) a c r C h b ε t x)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hsupp : tsupport ψ ⊆ window L) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    |(∫ x, ψ x * actualScalar g ℓ (ℓ ^ (2 * h)) a c (t, x)) -
      (∫ x, ψ x * actualScalar g ℓ (ℓ ^ (2 * h)) a c (s, x))| ≤
        sourceObservationCost ψ C b ε * |t - s| := by
  obtain ⟨hΘ, hR, hZ⟩ := actual_fields_smooth (δ := ℓ ^ (2 * h)) (a := a) (c := c) hg hℓ.ne'
  apply density_observation_increment hΘ hR hZ hψ hc hJ
    (by have hK := jetConstant_nonneg hC hb; positivity) hδ ?_ ?_ ?_ ?_ hs ht
  · intro v hv x hx
    exact densityResidual_of_source hg hℓ.ne' (Real.rpow_pos_of_pos hℓ (2 * h)).ne'
      (hdata v hv x (hsupp hx))
  · intro v hv x hx
    exact (scalar_first_jet_of_source hg hℓ hδ (hdata v hv x (hsupp hx))).1
  · intro v hv x hx
    exact (source_flux_bounds hg hℓ hδ hC hb hgap (hsupp hx) (hdata v hv x (hsupp hx))).1
  · intro v hv x hx
    exact (source_flux_bounds hg hℓ hδ hC hb hgap (hsupp hx) (hdata v hv x (hsupp hx))).2

theorem actual_spatial_lipschitz {u g : VelocityField} (hg : ContDiff ℝ ∞ g)
    {ℓ a c r C h b ε t L : ℝ}
    (hℓ : 0 < ℓ) (hδ : (ℓ ^ (2 * h)) ^ 2 ≤ 1) (hC : 0 ≤ C) (hb : 0 < b)
    (hdata : ∀ x ∈ window L, SampleData u g ℓ (ℓ ^ (2 * h)) a c r C h b ε t x) :
    LipschitzOnWith (4 * jetConstant C b).toNNReal
      (fun x => actualScalar g ℓ (ℓ ^ (2 * h)) a c (t, x)) (window L) := by
  have hK := jetConstant_nonneg hC hb
  have hΘ := (actual_fields_smooth (δ := ℓ ^ (2 * h)) (a := a) (c := c) hg hℓ.ne').1
  have hh := CIVRawScalarLipschitz.rectangle_lipschitz hΘ
    (show 0 ≤ 2 * jetConstant C b by positivity) (show 0 ≤ 2 * jetConstant C b by positivity)
    (fun x hx => ⟨(scalar_first_jet_of_source hg hℓ hδ (hdata x hx)).2 0,
      (scalar_first_jet_of_source hg hℓ hδ (hdata x hx)).2 1⟩)
  simpa only [window, show 2 * jetConstant C b + 2 * jetConstant C b = 4 * jetConstant C b by ring] using hh

end Mettapedia.FluidDynamics.NavierStokes.CIVRecedingObservations
