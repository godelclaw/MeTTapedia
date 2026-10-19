import MettapediaNS.CIVRecedingDivergence

/-!
# The limiting receding scalar equation

The complete actual residual and the products from one common
subsequence give radial diffusion with both transport components.
The equation is expressed as a sum of three compact test pairings.
Axial diffusion, curvature, swirl and internal-force terms have already
been paid in the prelimit residual. No ancient momentum equation is an
input or a conclusion.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRecedingScalarEquation

open Set Filter Function MeasureTheory
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open CIVCirculation CIVComponentRescaling CIVPartialDiffusion CIVRecedingGeometry
open CIVRecedingActual CIVRecedingPrices CIVRecedingDriftCompactness CIVRecedingJointLimits
open CIVRecedingScalarCompactness CIVRecedingScalarProducts CIVRecedingWeakPrices
open CIVActualScalarLipschitz
open scoped Topology ContDiff NNReal

def linearTest (φ : Profile) : Profile := fun p =>
  directional (1, (0, 0)) φ p +
    directional (spaceDirection 0) (directional (spaceDirection 0) φ) p

def scalarPairing (q V W φ : Profile) (K : Set ProfilePoint) : ℝ :=
  (∫ p in K, q p * linearTest φ p) +
    (∫ p in K, q p * V p * directional (spaceDirection 0) φ p) +
    (∫ p in K, q p * W p * directional (spaceDirection 1) φ p)

theorem linearTest_smooth {φ : Profile} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (linearTest φ) :=
  (directional_smooth hφ _).add (directional_smooth (directional_smooth hφ _) _)

private theorem bounded_on_compact {ψ : Profile} (hψ : Continuous ψ)
    {K : Set ProfilePoint} (hK : IsCompact K) :
    ∃ L : ℝ≥0, ∀ᵐ p ∂volume.restrict K, |ψ p| ≤ L := by
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hψ.continuousOn
  refine ⟨D.toNNReal, ?_⟩
  filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
  have hh : |ψ p| ≤ D := by simpa only [Real.norm_eq_abs] using hD p hp
  exact hh.trans (Real.le_coe_toNNReal D)

/-- The principal actual integral is exactly the three scalar and
transport pairings on a compact region containing the whole test support. -/
theorem principal_integral_eq_pairing {g : VelocityField} (hg : ContDiff ℝ ∞ g)
    {ℓ δ a c : ℝ} (hℓ : ℓ ≠ 0) {φ : Profile} (hφ : ContDiff ℝ ∞ φ)
    {K : Set ProfilePoint} (hK : IsCompact K) (hs : tsupport φ ⊆ K) :
    (∫ p, principalIntegrand g ℓ δ a c φ p) =
      scalarPairing (actualScalar g ℓ δ a c)
        (observation g ℓ δ a c (0, none)) (observation g ℓ δ a c (1, none)) φ K := by
  have hΘ := (actual_fields_smooth (δ := δ) (a := a) (c := c) hg hℓ).1.continuous
  have hV := (translatedComponent_smooth hg ℓ δ a c 0).continuous
  have hW := (translatedComponent_smooth hg ℓ δ a c 2).continuous
  have h0 := hΘ.mul (linearTest_smooth hφ).continuous
  have h1 := (hΘ.mul hV).mul (directional_smooth hφ (spaceDirection 0)).continuous
  have h2 := (hΘ.mul hW).mul (directional_smooth hφ (spaceDirection 1)).continuous
  have hrestrict : (∫ p in K, principalIntegrand g ℓ δ a c φ p) =
      ∫ p, principalIntegrand g ℓ δ a c φ p := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    have hn : p ∉ tsupport φ := fun hh => hp (hs hh)
    have hnR : p ∉ tsupport (directional (spaceDirection 0) φ) :=
      fun hh => hn ((tsupport_fderiv_apply_subset ℝ (spaceDirection 0)) hh)
    simp only [principalIntegrand, directional, fderiv_of_notMem_tsupport ℝ hn,
      fderiv_of_notMem_tsupport ℝ hnR, _root_.zero_apply, add_zero, mul_zero]
  rw [← hrestrict]
  have he : principalIntegrand g ℓ δ a c φ = fun p =>
      actualScalar g ℓ δ a c p * linearTest φ p +
        actualScalar g ℓ δ a c p * translatedComponent g ℓ δ a c 0 p *
          directional (spaceDirection 0) φ p +
        actualScalar g ℓ δ a c p * translatedComponent g ℓ δ a c 2 p *
          directional (spaceDirection 1) φ p := by
    funext p
    simp only [principalIntegrand, linearTest]
    ring
  rw [he]
  have ha := integral_add (μ := volume.restrict K)
    ((h0.continuousOn.integrableOn_compact hK).add (h1.continuousOn.integrableOn_compact hK))
    (h2.continuousOn.integrableOn_compact hK)
  have hb := integral_add (μ := volume.restrict K)
    (h0.continuousOn.integrableOn_compact hK) (h1.continuousOn.integrableOn_compact hK)
  simp only [Pi.add_apply, Pi.mul_apply] at ha hb
  rw [ha, hb]
  simp only [scalarPairing, observation, physicalComponent, Fin.reduceEq, ite_true, ite_false]

/-- The SAME actual residual and joint products identify the partially
diffusive limiting equation. Only the already-derived scalar bound is
used for the linear term; no drift equation or extra source is supplied. -/
theorem equation_of_actual_residual
    {u : VelocityField} {G : ℕ → VelocityField} {ℓ a c : ℕ → ℝ} {r C h ε T : ℝ}
    (hG : ∀ n, ContDiff ℝ ∞ (G n)) (hℓ : ∀ n, 0 < ℓ n)
    (hC : 0 ≤ C) (hT : T < 0)
    (hsmall : ∀ᶠ n in atTop, ((ℓ n) ^ (2 * h)) ^ 2 ≤ 1)
    (hsource : ∀ A L b : ℝ, 0 < b → ∀ᶠ n in atTop,
      ∀ t ∈ Icc (-A) (-b), ∀ x ∈ window L,
        SampleData u (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n) r C h b ε t x)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {q : C(AncientDomain T, ℝ)}
    (hlim : ∀ S, IsCompact S → TendstoUniformlyOn
      (fun n p => actualScalar (G (σ n)) (ℓ (σ n)) ((ℓ (σ n)) ^ (2 * h))
        (a (σ n)) (c (σ n)) p.1) q atTop S)
    {v : Observation → Profile} (k : ℕ)
    (hproducts : ∀ i (ψ : Profile) (L : ℝ≥0),
      AEStronglyMeasurable ψ (volume.restrict (cylinder T k)) →
      (∀ᵐ p ∂volume.restrict (cylinder T k), |ψ p| ≤ L) →
      Tendsto (fun n => ∫ p in cylinder T k,
        actualScalar (G (σ n)) (ℓ (σ n)) ((ℓ (σ n)) ^ (2 * h)) (a (σ n)) (c (σ n)) p *
        observation (G (σ n)) (ℓ (σ n)) ((ℓ (σ n)) ^ (2 * h)) (a (σ n)) (c (σ n)) i p * ψ p)
        atTop (𝓝 (∫ p in cylinder T k, timeExtension q p * v i p * ψ p)))
    {φ : Profile} (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ cylinder T k)
    (hres : Tendsto (fun n => ∫ p, principalIntegrand (G (σ n)) (ℓ (σ n))
      ((ℓ (σ n)) ^ (2 * h)) (a (σ n)) (c (σ n)) φ p) atTop (𝓝 0)) :
    scalarPairing (timeExtension q) (v (0, none)) (v (1, none)) φ (cylinder T k) = 0 := by
  have hK := cylinder_compact T k
  obtain ⟨L0, hL0⟩ := bounded_on_compact (linearTest_smooth hφ).continuous hK
  obtain ⟨L1, hL1⟩ := bounded_on_compact (directional_smooth hφ (spaceDirection 0)).continuous hK
  obtain ⟨L2, hL2⟩ := bounded_on_compact (directional_smooth hφ (spaceDirection 1)).continuous hK
  have hJ := jetConstant_nonneg hC (neg_pos.mpr hT)
  let M : ℝ≥0 := ⟨2 * jetConstant C (-T), by positivity⟩
  have h0 := tendsto_weighted_scalar
    (fun n => (actual_fields_smooth (δ := (ℓ n) ^ (2 * h)) (a := a n) (c := c n)
      (hG n) (hℓ n).ne').1.continuous) hσ hlim hK (fun p hp => cylinder_time_le T k hp)
    M L0 (eventual_scalar_bound hG hℓ hT hsmall hsource k)
    (linearTest_smooth hφ).continuous.aestronglyMeasurable hL0
  have h1 := hproducts (0, none) _ L1
    (directional_smooth hφ (spaceDirection 0)).continuous.aestronglyMeasurable hL1
  have h2 := hproducts (1, none) _ L2
    (directional_smooth hφ (spaceDirection 1)).continuous.aestronglyMeasurable hL2
  have he (n : ℕ) := principal_integral_eq_pairing
    (δ := (ℓ (σ n)) ^ (2 * h)) (a := a (σ n)) (c := c (σ n))
    (hG (σ n)) (hℓ (σ n)).ne' hφ hK hs
  simp_rw [he, scalarPairing] at hres
  exact tendsto_nhds_unique ((h0.add h1).add h2) hres

end Mettapedia.FluidDynamics.NavierStokes.CIVRecedingScalarEquation
