import MettapediaNS.CIVRecedingActual

/-!
# Amplitude prices for the actual translated scalar equation

The scalar and its first spatial derivatives are paid by the same mean
velocity's first and second derivatives. Curvature and swirl fluxes have
an inverse-radius price. The internal force is priced only in amplitude,
with its distinct radial and axial scaling. All quantities refer to the
same smooth representative on its original-fluid agreement domain.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRecedingPrices

open Set Filter Function MeasureTheory
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open CIVCirculation CIVComponentRescaling CIVPartialDiffusion CIVRawPotentialVorticity
open CIVAngularEquation CIVAngularSmooth CIVRawScalarSources CIVRawCurlForce
open CIVRecedingEquation CIVRecedingWeakEquation CIVRecedingGeometry CIVRecedingActual
open CIVActualScalarLipschitz CIVRawScalarLipschitz CIVRawCirculationRescaling
open CIVSwirlAxisBound
open scoped Topology ContDiff

def translatedComponent (g : VelocityField) (ℓ δ a c : ℝ) (i : Fin 3) : Profile :=
  translate a (scaled ℓ δ c (if i = 0 then ℓ else ℓ * δ) (component (meanVelocity g) i))

def curvatureFlux (g : VelocityField) (ℓ δ a c : ℝ) : Profile :=
  translate a (normalizedPotential (meanVelocity g) ℓ δ c)

def swirlFlux (g : VelocityField) (ℓ δ a c : ℝ) : Profile :=
  translate a (radiusProduct (fun p => (swirlCoefficient (meanVelocity g) ℓ δ c p) ^ 2))

def radialForceFlux (g : VelocityField) (ℓ δ a c : ℝ) : Profile :=
  translate a (radiusProduct (radialForce (internalForce g) ℓ δ c))

def axialForceFlux (g : VelocityField) (ℓ δ a c : ℝ) : Profile :=
  translate a (axialForce (internalForce g) ℓ δ c)

private theorem shift (a : ℝ) (p : ProfilePoint) :
    p + (0, (a, 0)) = (p.1, (p.2.1 + a, p.2.2)) := by
  ext <;> simp

theorem translatedComponent_smooth {g : VelocityField} (hg : ContDiff ℝ ∞ g)
    (ℓ δ a c : ℝ) (i : Fin 3) : ContDiff ℝ ∞ (translatedComponent g ℓ δ a c i) :=
  translate_smooth (scaled_smooth
    (CIVMeridianProfiles.component_smooth (meanVelocity_contDiff hg) i) _ _ _ _) a

theorem component_jet_of_source
    {u g : VelocityField} {ℓ a c r C h b ε t : ℝ} {x : Plane}
    (hℓ : 0 < ℓ)
    (D : SampleData u g ℓ (ℓ ^ (2 * h)) a c r C h b ε t x) (i : Fin 3) :
    |translatedComponent g ℓ (ℓ ^ (2 * h)) a c i (t, x)| ≤ jetConstant C b ∧
      (∀ j : Fin 2, |directional (spaceDirection j)
        (translatedComponent g ℓ (ℓ ^ (2 * h)) a c i) (t, x)| ≤ jetConstant C b) ∧
      (∀ j k : Fin 2, |directional (spaceDirection j) (directional (spaceDirection k)
        (translatedComponent g ℓ (ℓ ^ (2 * h)) a c i)) (t, x)| ≤ jetConstant C b) := by
  simpa only [translatedComponent, component_amplitude hℓ h i] using D.common_jet i

/-- On the actual translated domain the scalar is the genuine curl
numerator. Equality holds in a neighbourhood, so it also identifies
its derivatives. Only qualitative smoothness is used here. -/
theorem actualScalar_curl_germ {g : VelocityField} (hg : ContDiff ℝ ∞ g)
    (ℓ δ a c : ℝ) {p : ProfilePoint} (hR : p.2.1 + a ≠ 0) :
    actualScalar g ℓ δ a c =ᶠ[𝓝 p]
      numerator δ (translatedComponent g ℓ δ a c 0) (translatedComponent g ℓ δ a c 2) := by
  have hV := scaled_smooth (CIVMeridianProfiles.component_smooth (meanVelocity_contDiff hg) 0)
    ℓ δ c ℓ
  have hW := scaled_smooth (CIVMeridianProfiles.component_smooth (meanVelocity_contDiff hg) 2)
    ℓ δ c (ℓ * δ)
  have hn : ∀ᶠ z : ProfilePoint in 𝓝 p, z.2.1 + a ≠ 0 :=
    (continuous_snd.fst.add continuous_const).continuousAt (eventually_ne_nhds hR)
  filter_upwards [hn] with z hz
  simp only [actualScalar, translate, radiusProduct, normalizedPotential, scalar, axisQuotient,
    shift, hz, ite_false, numerator, translatedComponent, Fin.reduceEq, ite_true, ite_false,
    directional_translate hV, directional_translate hW]
  field_simp

private theorem abs_combination_le {δ A B K : ℝ} (hδ : δ ^ 2 ≤ 1)
    (hA : |A| ≤ K) (hB : |B| ≤ K) : |δ ^ 2 * A - B| ≤ 2 * K := by
  have hh := abs_sub (δ ^ 2 * A) B
  rw [abs_mul, abs_of_nonneg (sq_nonneg δ)] at hh
  have hm := mul_le_mul_of_nonneg_right hδ (abs_nonneg A)
  nlinarith only [hh, hm, hA, hB]

/-- No third velocity derivative or inverse-radius factor is needed
to bound the scalar's first spatial derivatives in this geometry. -/
theorem scalar_first_jet_of_source
    {u g : VelocityField} (hg : ContDiff ℝ ∞ g) {ℓ a c r C h b ε t : ℝ} {x : Plane}
    (hℓ : 0 < ℓ) (hδ : (ℓ ^ (2 * h)) ^ 2 ≤ 1)
    (D : SampleData u g ℓ (ℓ ^ (2 * h)) a c r C h b ε t x) :
    |actualScalar g ℓ (ℓ ^ (2 * h)) a c (t, x)| ≤ 2 * jetConstant C b ∧
      ∀ j : Fin 2, |directional (spaceDirection j)
        (actualScalar g ℓ (ℓ ^ (2 * h)) a c) (t, x)| ≤ 2 * jetConstant C b := by
  have he := actualScalar_curl_germ (p := (t, x)) hg ℓ (ℓ ^ (2 * h)) a c D.positive_radius.ne'
  have hV := component_jet_of_source hℓ D 0
  have hW := component_jet_of_source hℓ D 2
  refine ⟨?_, ?_⟩
  · rw [he.eq_of_nhds]
    exact abs_combination_le hδ (hV.2.1 1) (hW.2.1 0)
  · intro j
    have hd := congrArg (fun L : ProfilePoint →L[ℝ] ℝ => L (spaceDirection j)) he.fderiv_eq
    change directional (spaceDirection j) (actualScalar g ℓ (ℓ ^ (2 * h)) a c) (t, x) = _ at hd
    rw [hd]
    change |directional (spaceDirection j) (numerator (ℓ ^ (2 * h))
      (translatedComponent g ℓ (ℓ ^ (2 * h)) a c 0)
      (translatedComponent g ℓ (ℓ ^ (2 * h)) a c 2)) (t, x)| ≤ _
    rw [directional_numerator (translatedComponent_smooth hg _ _ _ _ 0)
      (translatedComponent_smooth hg _ _ _ _ 2)]
    exact abs_combination_le hδ (hV.2.2 j 1) (hW.2.2 j 0)

theorem curvature_price_of_source
    {u g : VelocityField} (hg : ContDiff ℝ ∞ g) {ℓ a c r C h b ε t L : ℝ} {x : Plane}
    (hℓ : 0 < ℓ) (hδ : (ℓ ^ (2 * h)) ^ 2 ≤ 1)
    (hL : L < a) (hx : x ∈ window L)
    (D : SampleData u g ℓ (ℓ ^ (2 * h)) a c r C h b ε t x) :
    |curvatureFlux g ℓ (ℓ ^ (2 * h)) a c (t, x)| ≤ 2 * jetConstant C b / (a - L) := by
  have hR : a - L ≤ x.1 + a := by linarith [hx.1.1]
  have he : actualScalar g ℓ (ℓ ^ (2 * h)) a c (t, x) =
      (x.1 + a) * curvatureFlux g ℓ (ℓ ^ (2 * h)) a c (t, x) := rfl
  have hh := (scalar_first_jet_of_source hg hℓ hδ D).1
  rw [he, abs_mul, abs_of_pos D.positive_radius] at hh
  apply (le_div_iff₀ (sub_pos.mpr hL)).mpr
  calc
    _ ≤ |curvatureFlux g ℓ (ℓ ^ (2 * h)) a c (t, x)| * (x.1 + a) :=
      mul_le_mul_of_nonneg_left hR (abs_nonneg _)
    _ ≤ _ := by simpa only [mul_comm] using hh

theorem swirl_price_of_source
    {u g : VelocityField} {ℓ a c r C h b ε t L : ℝ} {x : Plane}
    (hℓ : 0 < ℓ) (hL : L < a) (hx : x ∈ window L)
    (D : SampleData u g ℓ (ℓ ^ (2 * h)) a c r C h b ε t x) :
    |swirlFlux g ℓ (ℓ ^ (2 * h)) a c (t, x)| ≤ (jetConstant C b) ^ 2 / (a - L) := by
  have hS := (component_jet_of_source hℓ D 1).1
  have hR : a - L ≤ x.1 + a := by linarith [hx.1.1]
  have he : swirlFlux g ℓ (ℓ ^ (2 * h)) a c (t, x) =
      (translatedComponent g ℓ (ℓ ^ (2 * h)) a c 1 (t, x)) ^ 2 / (x.1 + a) := by
    simp only [swirlFlux, translatedComponent, translate, radiusProduct, swirlCoefficient,
      axisQuotient, shift, D.positive_radius.ne', ite_false, Fin.reduceEq]
    field_simp
  rw [he, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos D.positive_radius]
  have hsq : (translatedComponent g ℓ (ℓ ^ (2 * h)) a c 1 (t, x)) ^ 2 ≤
      (jetConstant C b) ^ 2 := by
    nlinarith only [sq_abs (translatedComponent g ℓ (ℓ ^ (2 * h)) a c 1 (t, x)),
      mul_self_le_mul_self (abs_nonneg _) hS]
  exact (div_le_div_of_nonneg_right hsq D.positive_radius.le).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) (sub_pos.mpr hL) hR)

/-- The two force amplitudes are observations of the same internal
Reynolds force; their derivatives never appear on the right. -/
theorem force_prices_of_source
    {u g : VelocityField} (hg : ContDiff ℝ ∞ g) {ℓ δ a c r C h b ε t : ℝ} {x : Plane}
    (hℓ : 0 ≤ ℓ) (hδ : 0 ≤ δ) (D : SampleData u g ℓ δ a c r C h b ε t x) :
    |radialForceFlux g ℓ δ a c (t, x)| ≤ ε ^ 2 / (b * Real.sqrt b) ∧
      |axialForceFlux g ℓ δ a c (t, x)| ≤ δ * (ε ^ 2 / (b * Real.sqrt b)) := by
  have hh := force_amplitudes (CIVActualCurlForceLimit.internalForce_smooth hg)
    (CIVActualCurlForceLimit.internalForce_equivariant hg) hℓ hδ
    (t, (x.1 + a, x.2)) D.positive_radius.le D.force_price
  simpa only [radialForceFlux, axialForceFlux, translate, radiusProduct, shift,
    abs_mul, abs_of_pos D.positive_radius] using hh

/-- This decomposition retains the curvature, swirl and both force
components before any limit. -/
theorem actual_fluxes_eq (g : VelocityField) (ℓ δ a c : ℝ) (p : ProfilePoint) :
    actualRadialFlux g ℓ δ a c p =
      translatedComponent g ℓ δ a c 0 p * actualScalar g ℓ δ a c p -
        curvatureFlux g ℓ δ a c p + axialForceFlux g ℓ δ a c p ∧
    actualAxialFlux g ℓ δ a c p =
      translatedComponent g ℓ δ a c 2 p * actualScalar g ℓ δ a c p -
        swirlFlux g ℓ δ a c p - δ ^ 2 * radialForceFlux g ℓ δ a c p := by
  simp only [actualRadialFlux, actualAxialFlux, actualScalar, translatedComponent,
    curvatureFlux, swirlFlux, radialForceFlux, axialForceFlux, translate, radiusProduct,
    radialFlux, axialFlux, Fin.reduceEq, ite_true, ite_false]
  constructor <;> ring

end Mettapedia.FluidDynamics.NavierStokes.CIVRecedingPrices
