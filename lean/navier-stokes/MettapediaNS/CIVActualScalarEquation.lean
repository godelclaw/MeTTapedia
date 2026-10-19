import MettapediaNS.CIVScalarSourceLimit
import MettapediaNS.CIVCurlForceRescaling

/-!
# The actual limiting partial-diffusion equation

The same extracted scalar, drift components and derivative components
are inserted into the literal prelimit adjoint identity. Force amplitudes
remove the actual computed residual. The axial viscosity vanishes, and
the swirl flux is removed under the separately stated circulation-decay
input. The limiting equation is a conclusion, not a compactness premise.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVActualScalarEquation

open Set Filter Function MeasureTheory
open CIVPotentialLift CIVPotentialRescaling CIVPartialDiffusion CIVLiftedWeakEquation
open CIVScalarCompactness CIVScalarAxisLimit CIVDriftCompactness CIVScalarWeakLimit
open CIVScalarSourceLimit CIVCurlForcePairing CIVCurlForceRescaling CIVAxisymmetricVorticity
open CIVWeakTimeEquation
open _root_.NavierStokes.AxisymmetricFields (Profile)
open _root_.NavierStokes.AxisymmetricResidual (velocity pressure)
open _root_.NavierStokes.ProblemStatement (spatialDivergence navierStokesResidual)
open scoped Topology ContDiff NNReal

/-- A bound on the actual Cartesian force gives both normalized
amplitudes required by the weak curl price. No force derivative enters. -/
theorem rescaled_force_amplitudes (Bf Ff Uf : Profile) {ℓ δ c M : ℝ}
    (hℓ : 0 ≤ ℓ) (hδ : 0 ≤ δ) (t : ℝ) (y : LiftSpace)
    (hf : ‖velocity Bf Ff Uf (ℓ ^ 2 * t, forceSample ℓ δ c y)‖ ≤ M) :
    ‖y.1‖ * |lift (scaledProfile ℓ δ c (-(ℓ ^ 4)) Bf) t y| ≤ ℓ ^ 3 * M ∧
      |lift (scaledProfile ℓ δ c (ℓ ^ 3 * δ) Uf) t y| ≤ δ * (ℓ ^ 3 * M) := by
  have hx : |(velocity Bf Ff Uf (ℓ ^ 2 * t, forceSample ℓ δ c y)) 0| ≤ M := by
    simpa only [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (velocity Bf Ff Uf (ℓ ^ 2 * t, forceSample ℓ δ c y)) 0).trans hf
  have hz : |(velocity Bf Ff Uf (ℓ ^ 2 * t, forceSample ℓ δ c y)) 2| ≤ M := by
    simpa only [Real.norm_eq_abs] using
      (PiLp.norm_apply_le (velocity Bf Ff Uf (ℓ ^ 2 * t, forceSample ℓ δ c y)) 2).trans hf
  simp only [velocity, _root_.NavierStokes.AxisymmetricResidual.pack_zero,
    _root_.NavierStokes.AxisymmetricResidual.componentX,
    _root_.NavierStokes.AxisymmetricResidual.lift, profilePoint_forceSample] at hx
  simp only [forceSample, _root_.NavierStokes.AxisymmetricResidual.pack_zero,
    _root_.NavierStokes.AxisymmetricResidual.pack_one, zero_mul, add_zero,
    abs_neg, abs_mul, abs_of_nonneg hℓ, abs_of_nonneg (norm_nonneg y.1)] at hx
  simp only [velocity, _root_.NavierStokes.AxisymmetricResidual.pack_two,
    _root_.NavierStokes.AxisymmetricResidual.lift, profilePoint_forceSample] at hz
  constructor
  · have hh := mul_le_mul_of_nonneg_left hx (pow_nonneg hℓ 3)
    dsimp only [lift, scaledProfile]
    rw [abs_mul, abs_neg, abs_pow, abs_of_nonneg hℓ]
    convert hh using 1 <;> first | rfl | ring
  · have hh := mul_le_mul_of_nonneg_left hz (mul_nonneg hδ (pow_nonneg hℓ 3))
    dsimp only [lift, scaledProfile]
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hℓ, abs_of_nonneg hδ]
    convert hh using 1 <;> first | rfl | ring

/-- Literal Cartesian momentum and incompressibility on the sampled
compact set produce the joint almost-everywhere force identification.
The axis is discarded only as the already justified null set. -/
theorem rescaled_force_matching_spacetime {B F U P Bf Ff Uf : Profile}
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hU : ContDiff ℝ ∞ U) (hP : ContDiff ℝ ∞ P)
    (hBf : ContDiff ℝ ∞ Bf) (hFf : ContDiff ℝ ∞ Ff) (hUf : ContDiff ℝ ∞ Uf)
    (ℓ δ c : ℝ) (hℓ : ℓ ≠ 0) (hδ : δ ≠ 0) (K : Set (ℝ × LiftSpace))
    (hdiv : ∀ p ∈ K, 0 < ‖p.2.1‖ →
      spatialDivergence (velocity B F U) (ℓ ^ 2 * p.1) (forceSample ℓ δ c p.2) = 0)
    (hforce : ∀ p ∈ K, 0 < ‖p.2.1‖ →
      (fun z => navierStokesResidual (velocity B F U) (pressure P) (ℓ ^ 2 * p.1) z)
        =ᶠ[𝓝 (forceSample ℓ δ c p.2)] (fun z => velocity Bf Ff Uf (ℓ ^ 2 * p.1, z))) :
    ∀ᵐ p : ℝ × LiftSpace, p ∈ K →
      lift (anisotropicResidual δ
        (scaledProfile ℓ δ c (ℓ ^ 2) B) (scaledProfile ℓ δ c (ℓ ^ 2 * δ) F)
        (scaledProfile ℓ δ c (ℓ * δ) U)
        (scaledProfile ℓ δ c (ℓ ^ 3 * δ) (potentialVorticity B U))) p.1 p.2 =
        normalizedForceSource δ (scaledProfile ℓ δ c (-(ℓ ^ 4)) Bf)
          (scaledProfile ℓ δ c (ℓ ^ 3 * δ) Uf) p.1 p.2 := by
  filter_upwards [ae_off_axis] with p hp
  intro hpK
  have hr : 0 < ‖p.2.1‖ := norm_pos_iff.mpr hp
  exact rescaled_residual_eq_force_source_at hB hF hU hP hBf hFf hUf ℓ δ c hδ p.1 p.2
    (forceSample ℓ δ c p.2) (profilePoint_forceSample ℓ δ c p.1 p.2)
    (forceSample_offAxis hℓ hr) (hdiv p hpK hr) (hforce p hpK hr)

/-- The actual tested limit equation, with finite integrals. All product
convergence is derived from the same weak observations and scalar limit.
Force matching and its amplitude bounds may hold only eventually on the
test cylinder. Decay of the normalized circulation is still an explicit
physical input, rather than a consequence asserted here. -/
theorem equation_test_of_actual_sources {B F U Q Bf Uf : ℕ → Profile} {δ : ℕ → ℝ}
    (hB : ∀ n, ContDiff ℝ ∞ (B n)) (hF : ∀ n, ContDiff ℝ ∞ (F n))
    (hU : ∀ n, ContDiff ℝ ∞ (U n)) (hQ : ∀ n, ContDiff ℝ ∞ (Q n))
    (hBf : ∀ n, ContDiff ℝ ∞ (Bf n)) (hUf : ∀ n, ContDiff ℝ ∞ (Uf n))
    (hδ : ∀ n, 0 ≤ δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    {T : ℝ} {q : C(AncientDomain T, ℝ)} {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hlim : ∀ S, IsCompact S →
      TendstoUniformlyOn (fun n p => lift (Q (σ n)) p.1.1 p.1.2) q atTop S)
    {K : Set (ℝ × LiftSpace)} (hK : IsCompact K) (hKT : ∀ p ∈ K, p.1 ≤ T)
    (M S A : ℝ≥0) (C : Coordinate × Option Coordinate → ℝ≥0)
    (hq : ∀ n p, p ∈ K → |lift (Q n) p.1 p.2| ≤ M)
    (ho : ∀ i n p, p ∈ K → |observation (B n) (U n) i p| ≤ C i)
    {v : Coordinate × Option Coordinate → (ℝ × LiftSpace) → ℝ}
    (hv : ∀ i, MemLp (v i) 2 (volume.restrict K))
    (hvb : ∀ i, ∀ᵐ p ∂volume.restrict K, |v i p| ≤ C i)
    (hweak : ∀ i χ, MemLp χ 2 (volume.restrict K) →
      Tendsto (fun n => ∫ p in K, observation (B (σ n)) (U (σ n)) i p * χ p)
        atTop (𝓝 (∫ p in K, v i p * χ p)))
    (hswirl : ∀ n p, p ∈ K → (lift (F n) p.1 p.2) ^ 2 ≤ S)
    (hcirc : ∀ᵐ p ∂volume.restrict K,
      Tendsto (fun n => ‖p.2.1‖ ^ 2 * lift (F (σ n)) p.1 p.2) atTop (𝓝 0))
    (hforce : ∀ᶠ n in atTop, ∀ᵐ p : ℝ × LiftSpace, p ∈ K →
      lift (anisotropicResidual (δ n) (B n) (F n) (U n) (Q n)) p.1 p.2 =
        normalizedForceSource (δ n) (Bf n) (Uf n) p.1 p.2)
    (hfr : ∀ᶠ n in atTop, ∀ p, p ∈ K → ‖p.2.1‖ * |lift (Bf n) p.1 p.2| ≤ A)
    (hfz : ∀ᶠ n in atTop, ∀ p, p ∈ K → |lift (Uf n) p.1 p.2| ≤ δ n * A)
    {Φ : ℝ × LiftSpace → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ)
    (hsupp : tsupport Φ ⊆ K) :
    Integrable (limitPairing q v Φ) volume ∧
      (∫ t, ∫ y, zeroExtension q (t, y) *
        testOperator radialDirection (limitDrift v) (limitDivergence v) (Function.curry Φ) t y) = 0 := by
  have hpart := tendsto_partialPairing hB hU hQ hlim hK hKT M C hq ho hv hvb hweak hΦ
  have hax := axial_pairing_tendsto_zero hQ hδ0 hK M hq hΦ
  have hsw := swirl_pairing_tendsto_zero_of_circulation (fun n => hF (σ n)) hK S
    (fun n => hswirl (σ n)) hcirc hΦ
  have hres := residual_pairing_tendsto_zero_of_force hB hF hU hQ hBf hUf hδ hδ0 hΦ hc A
    (hforce.mono fun n hn => hn.mono fun p hp hs => hp (hsupp hs))
    (hfr.mono fun n hn p hp => hn p (hsupp hp))
    (hfz.mono fun n hn p hp => hn p (hsupp hp))
  have hP (n : ℕ) :
      (∫ p in K, partialPairing (B (σ n)) (U (σ n)) (Q (σ n)) Φ p) =
      ∫ p, partialPairing (B (σ n)) (U (σ n)) (Q (σ n)) Φ p := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    exact partialPairing_eq_zero_off_support (hB (σ n)) (hU (σ n)) _ hΦ
      (fun hs => hp (hsupp hs))
  have hA (n : ℕ) : (∫ p in K, axialPairing (δ (σ n)) (Q (σ n)) Φ p) =
      ∫ p, axialPairing (δ (σ n)) (Q (σ n)) Φ p := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    exact axialPairing_eq_zero_off_support _ _ (fun hs => hp (hsupp hs))
  have hS (n : ℕ) : (∫ p in K, swirlPairing (F (σ n)) Φ p) =
      ∫ p, swirlPairing (F (σ n)) Φ p := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    exact swirlPairing_eq_zero_off_support _ (fun hs => hp (hsupp hs))
  have hid (n : ℕ) :
      (∫ p in K, partialPairing (B (σ n)) (U (σ n)) (Q (σ n)) Φ p) =
      -(∫ p, residualPairing (δ (σ n)) (B (σ n)) (F (σ n)) (U (σ n)) (Q (σ n)) Φ p) -
        (∫ p in K, axialPairing (δ (σ n)) (Q (σ n)) Φ p) +
        ∫ p in K, swirlPairing (F (σ n)) Φ p := by
    rw [hP, hA, hS]
    exact integral_partialPairing_eq_sources (hB (σ n)) (hF (σ n)) (hU (σ n)) (hQ (σ n)) _ hΦ hc
  have hterms := (((hres.2.comp hσ.tendsto_atTop).neg).sub
    (hax.2.comp hσ.tendsto_atTop)).add hsw.2
  have hz : Tendsto (fun n => ∫ p in K,
      partialPairing (B (σ n)) (U (σ n)) (Q (σ n)) Φ p) atTop (𝓝 0) := by
    simp_rw [hid]
    simpa only [Function.comp_def, neg_zero, sub_self, zero_add] using hterms
  have heq : (∫ p in K, limitPairing q v Φ p) = 0 :=
    tendsto_nhds_unique hpart.2.2 hz
  have hi : Integrable (limitPairing q v Φ) volume :=
    hpart.2.1.integrable_of_forall_notMem_eq_zero
      (fun p hp => limitPairing_eq_zero_off_support q v hΦ (fun hs => hp (hsupp hs)))
  have he : (∫ p in K, limitPairing q v Φ p) = ∫ p, limitPairing q v Φ p :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun p hp => limitPairing_eq_zero_off_support q v hΦ (fun hs => hp (hsupp hs)))
  have hFubini := integral_prod _ hi
  change (∫ p : ℝ × LiftSpace, limitPairing q v Φ p) =
    ∫ t, ∫ y, zeroExtension q (t, y) *
      testOperator radialDirection (limitDrift v) (limitDivergence v) (Function.curry Φ) t y at hFubini
  exact ⟨hi, by rw [← hFubini, ← he]; exact heq⟩

end Mettapedia.FluidDynamics.NavierStokes.CIVActualScalarEquation
