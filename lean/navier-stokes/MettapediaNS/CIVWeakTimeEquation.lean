import MettapediaNS.CIVPartialDiffusion

/-!
# The weak time equation of an actual spatial mollification

For the partially diffusive equation in Constantin--Ignatova--Vicol,
arXiv:2609.20803v2, Lemma 3.3, insert the genuine space-time test
`zeta(t) * eta(x-y)`. The resulting equation contains the actual partial
Laplacian of the convolution and the complete weak transport term.

The weak-solution definition records local integrability of the scalar,
flux and divergence correction and tests the equation against all smooth
compact space-time functions. It does not assume a time derivative,
time trace, energy inequality or comparison principle.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVWeakTimeEquation

open Set Filter Function MeasureTheory ContinuousLinearMap
open CIVPartialDiffusion CIVTransportCommutator
open scoped Topology ContDiff Convolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The adjoint test operator for `q_t + B.grad q = Delta_V q`.
Weak transport is `div(B q) - (div B) q`, so its correction has a plus
sign in the adjoint operator. -/
def testOperator {n : ℕ} (V : Fin n → E) (B : ℝ → E → E) (d : ℝ → E → ℝ)
    (φ : ℝ → E → ℝ) (t : ℝ) (y : E) : ℝ :=
  deriv (fun s => φ s y) t + fderiv ℝ (φ t) y (B t y) +
    d t y * φ t y + partialLaplacian V (φ t) y

/-- The distributional partial-diffusion equation on a time domain.
All spatial derivatives fall on tests; the scalar can be rough. -/
structure WeakSolutionOn {n : ℕ} (I : Set ℝ) (V : Fin n → E)
    (B : ℝ → E → E) (d q : ℝ → E → ℝ) (μ : Measure E) : Prop where
  divergence : ∀ t ∈ I, HasWeakDivergence (B t) (d t) μ
  scalar_locallyIntegrable : LocallyIntegrableOn (uncurry q) (I ×ˢ univ) (volume.prod μ)
  flux_locallyIntegrable : LocallyIntegrableOn
    (fun p : ℝ × E => q p.1 p.2 • B p.1 p.2) (I ×ˢ univ) (volume.prod μ)
  correction_locallyIntegrable : LocallyIntegrableOn
    (fun p : ℝ × E => q p.1 p.2 * d p.1 p.2) (I ×ˢ univ) (volume.prod μ)
  equation : ∀ φ : ℝ → E → ℝ, ContDiff ℝ ∞ (uncurry φ) →
    HasCompactSupport (uncurry φ) → tsupport (uncurry φ) ⊆ I ×ˢ univ →
    (∫ t, ∫ y, q t y * testOperator V B d φ t y ∂μ) = 0

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem product_test_support {ζ : ℝ → ℝ} {ψ : E → ℝ} :
    tsupport (fun p : ℝ × E => ζ p.1 * ψ p.2) ⊆ tsupport ζ ×ˢ tsupport ψ := by
  apply closure_minimal _ ((isClosed_tsupport ζ).prod (isClosed_tsupport ψ))
  intro p hp
  have hn : ζ p.1 ≠ 0 ∧ ψ p.2 ≠ 0 := mul_ne_zero_iff.mp hp
  exact ⟨subset_tsupport ζ hn.1, subset_tsupport ψ hn.2⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem product_test_compact {ζ : ℝ → ℝ} {ψ : E → ℝ}
    (hζ : HasCompactSupport ζ) (hψ : HasCompactSupport ψ) :
    HasCompactSupport (fun p : ℝ × E => ζ p.1 * ψ p.2) :=
  (hζ.isCompact.prod hψ.isCompact).of_isClosed_subset
    (isClosed_tsupport _) product_test_support

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
private theorem weighted_integrable {q ψ : E → ℝ} (hq : LocallyIntegrable q μ)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun y => q y * ψ y) μ := by
  simpa only [smul_eq_mul, mul_comm] using
    hq.integrable_smul_left_of_hasCompactSupport hψ hc

/-- The actual weak equation, tested with a temporal test times a spatial
kernel, gives the scalar weak time derivative of the convolution. -/
theorem convolution_weak_time_equation {n : ℕ} {I : Set ℝ} {V : Fin n → E}
    {B : ℝ → E → E} {d q : ℝ → E → ℝ}
    (hweak : WeakSolutionOn I V B d q μ)
    (hB : ∀ t, Continuous (B t)) (hq : ∀ t, LocallyIntegrable (q t) μ)
    (hqd : ∀ t, LocallyIntegrable (fun y => q t y * d t y) μ)
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (hζI : tsupport ζ ⊆ I) (x : E) :
    (∫ t, (q t ⋆[lsmul ℝ ℝ, μ] η) x * deriv ζ t +
      (partialLaplacian V (q t ⋆[lsmul ℝ ℝ, μ] η) x -
        smoothedTransport (μ := μ) (B t) (d t) η (q t) x) * ζ t) = 0 := by
  let ψ : E → ℝ := fun y => η (x - y)
  let φ : ℝ → E → ℝ := fun t y => ζ t * ψ y
  have hψ : ContDiff ℝ ∞ ψ := hη.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.subLeft x)
  have hφ : ContDiff ℝ ∞ (uncurry φ) :=
    (hζ.comp contDiff_fst).mul (hψ.comp contDiff_snd)
  have hφc : HasCompactSupport (uncurry φ) := product_test_compact hζc hψc
  have hφI : tsupport (uncurry φ) ⊆ I ×ˢ univ :=
    product_test_support.trans (Set.prod_mono hζI (subset_univ _))
  have heq := hweak.equation φ hφ hφc hφI
  have htime (t : ℝ) (y : E) : deriv (fun s => φ s y) t = deriv ζ t * η (x - y) := by
    exact deriv_mul_const_field _
  have hspace (t : ℝ) (y : E) :
      fderiv ℝ (φ t) y (B t y) = -(ζ t * fderiv ℝ η (x - y) (B t y)) := by
    change directional (B t y) (fun z => ζ t * ψ z) y = _
    rw [directional_const_mul hψ, directional_reflect hη x (B t y)]
    simp only [directional, mul_neg]
  have hdiff (t : ℝ) (y : E) :
      partialLaplacian V (φ t) y = ζ t * partialLaplacian V η (x - y) := by
    change partialLaplacian V (fun z => ζ t * ψ z) y = _
    rw [partialLaplacian_const_mul hψ, partialLaplacian_reflect hη V x]
  have hinner (t : ℝ) :
      (∫ y, q t y * testOperator V B d φ t y ∂μ) =
      (q t ⋆[lsmul ℝ ℝ, μ] η) x * deriv ζ t +
      (partialLaplacian V (q t ⋆[lsmul ℝ ℝ, μ] η) x -
        smoothedTransport (μ := μ) (B t) (d t) η (q t) x) * ζ t := by
    have hi0 : Integrable (fun y => q t y * η (x - y)) μ :=
      weighted_integrable (hq t) hψ.continuous hψc
    have hiB : Integrable (fun y => q t y * fderiv ℝ η (x - y) (B t y)) μ := by
      have hcont : Continuous (fun y => fderiv ℝ η (x - y) (B t y)) :=
        ((hη.fderiv_right (m := ∞) (by simp)).continuous.comp
          (continuous_const.sub continuous_id)).clm_apply (hB t)
      have hcomp : HasCompactSupport (fun y => fderiv ℝ η (x - y) (B t y)) := by
        apply ((hc.fderiv ℝ).comp_homeomorph (Homeomorph.subLeft x)).mono
        exact fun y => mt fun hy : fderiv ℝ η (x - y) = 0 => by simp [hy]
      exact weighted_integrable (hq t) hcont hcomp
    have hid : Integrable (fun y => q t y * (η (x - y) * d t y)) μ := by
      have h := weighted_integrable (hqd t) hψ.continuous hψc
      simpa only [ψ, mul_assoc, mul_left_comm, mul_comm] using h
    have hiΔ : Integrable (fun y => q t y * partialLaplacian V η (x - y)) μ :=
      weighted_integrable (hq t)
        ((partialLaplacian_smooth hη V).continuous.comp (continuous_const.sub continuous_id))
        ((partialLaplacian_compact hc V).comp_homeomorph (Homeomorph.subLeft x))
    have integrand_eq : (fun y => q t y * testOperator V B d φ t y) =
        (fun y => (q t y * η (x - y)) * deriv ζ t +
          (q t y * partialLaplacian V η (x - y) -
            (q t y * fderiv ℝ η (x - y) (B t y) - q t y * (η (x - y) * d t y))) * ζ t) := by
      funext y
      simp only [testOperator, htime, hspace, hdiff, φ, ψ]
      ring
    have hiT : Integrable (fun y => q t y * fderiv ℝ η (x - y) (B t y) -
        q t y * (η (x - y) * d t y)) μ := hiB.sub hid
    have hiR : Integrable (fun y => q t y * partialLaplacian V η (x - y) -
        (q t y * fderiv ℝ η (x - y) (B t y) -
          q t y * (η (x - y) * d t y))) μ := hiΔ.sub hiT
    rw [integrand_eq, integral_add (hi0.mul_const (deriv ζ t)) (hiR.mul_const (ζ t)),
      integral_mul_const, integral_mul_const, integral_sub hiΔ hiT,
      integral_sub hiB hid, partialLaplacian_convolution V (hq t) hη hc,
      convolution_def, convolution_def, smoothedTransport]
    simp only [lsmul_apply, smul_eq_mul]
    have hsub := integral_sub hiB hid
    simp_rw [mul_sub]
    rw [hsub]
  simpa only [hinner] using heq

/-- The same weak time equation in the commutator form used by CIV.
Every term is the actual smoothing, drift or partial diffusion. -/
theorem convolution_weak_time_equation_commutator {n : ℕ} {I : Set ℝ} {V : Fin n → E}
    {B : ℝ → E → E} {d q : ℝ → E → ℝ}
    (hweak : WeakSolutionOn I V B d q μ)
    (hB : ∀ t, Continuous (B t)) (hq : ∀ t, LocallyIntegrable (q t) μ)
    (hqd : ∀ t, LocallyIntegrable (fun y => q t y * d t y) μ)
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (hζI : tsupport ζ ⊆ I) (x : E) :
    (∫ t, (q t ⋆[lsmul ℝ ℝ, μ] η) x * deriv ζ t +
      (partialLaplacian V (q t ⋆[lsmul ℝ ℝ, μ] η) x -
        fderiv ℝ (q t ⋆[lsmul ℝ ℝ, μ] η) x (B t x) +
        transportCommutator (μ := μ) (B t) (d t) η (q t) x) * ζ t) = 0 := by
  convert convolution_weak_time_equation hweak hB hq hqd hη hc hζ hζc hζI x using 1
  congr 1
  funext t
  unfold transportCommutator
  ring

end Mettapedia.FluidDynamics.NavierStokes.CIVWeakTimeEquation
