import MettapediaNS.CIVRawDriftWeakLimit

/-!
# The partially diffusive equation of the actual common limits

Strong scalar convergence and the six joint scalar--observation products
identify the entire surviving adjoint equation. Only radial diffusion
remains. The trace is the same sixth observation used in the actual weak
divergence identity; it is not silently set to zero. All pairings are
integrable before their integrals are compared.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRawScalarWeakLimit

open Set Filter Function MeasureTheory
open _root_.NavierStokes.AxisymmetricFields (Profile)
open CIVPotentialLift CIVPartialDiffusion CIVRawScalarSources CIVRawLiftEquation
open CIVAxisResidual CIVRawDriftCompactness CIVScalarCompactness
open CIVDriftCompactness (Coordinate)
open CIVScalarAxisLimit (zeroExtension)
open CIVRawDriftWeakLimit (limitDrift weight weight_continuous weight_compact)
open scoped Topology ContDiff NNReal

private def linearWeight (Φ : (ℝ × LiftSpace) → ℝ) : (ℝ × LiftSpace) → ℝ :=
  fun p => directional (1, 0) Φ p + partialLaplacian (fun i => (0, radialDirection i)) Φ p

private theorem linearWeight_smooth {Φ : (ℝ × LiftSpace) → ℝ} (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (linearWeight Φ) :=
  (directional_smooth hΦ _).add (partialLaplacian_smooth hΦ _)

private theorem linearWeight_compact {Φ : (ℝ × LiftSpace) → ℝ} (hc : HasCompactSupport Φ) :
    HasCompactSupport (linearWeight Φ) :=
  (directional_compact hc _).add (partialLaplacian_compact hc _)

def prelimitPairing (B W Q : Profile) (Φ : (ℝ × LiftSpace) → ℝ) : (ℝ × LiftSpace) → ℝ :=
  pairing (rawLift Q) (rawDrift B W) (fun p => -2 * rawLift B p) Φ

def limitPairing {T : ℝ} (q : C(AncientDomain T, ℝ))
    (a : Option Coordinate → (ℝ × LiftSpace) → ℝ) (Φ : (ℝ × LiftSpace) → ℝ) :
    (ℝ × LiftSpace) → ℝ := pairing (zeroExtension q) (limitDrift a) (a none) Φ

private theorem prelimitPairing_eq_sum (B W Q : Profile) (Φ : (ℝ × LiftSpace) → ℝ)
    (p : ℝ × LiftSpace) :
    prelimitPairing B W Q Φ p = rawLift Q p * linearWeight Φ p +
      ∑ i : Option Coordinate, rawLift Q p * observation B W i p * weight Φ i p := by
  calc
    _ = rawLift Q p * linearWeight Φ p +
        rawLift Q p * CIVRawDriftWeakLimit.prelimitPairing B W Φ p := by
      rw [prelimitPairing, pairing_eq]
      dsimp only [linearWeight, CIVRawDriftWeakLimit.prelimitPairing]
      ring
    _ = _ := by rw [CIVRawDriftWeakLimit.prelimitPairing_eq_sum, Finset.mul_sum]; simp only [mul_assoc]

private theorem limitPairing_eq_sum {T : ℝ} (q : C(AncientDomain T, ℝ))
    (a : Option Coordinate → (ℝ × LiftSpace) → ℝ) (Φ : (ℝ × LiftSpace) → ℝ)
    (p : ℝ × LiftSpace) :
    limitPairing q a Φ p = zeroExtension q p * linearWeight Φ p +
      ∑ i : Option Coordinate, zeroExtension q p * a i p * weight Φ i p := by
  calc
    _ = zeroExtension q p * linearWeight Φ p +
        zeroExtension q p * CIVRawDriftWeakLimit.limitPairing a Φ p := by
      rw [limitPairing, pairing_eq]
      dsimp only [linearWeight, CIVRawDriftWeakLimit.limitPairing]
      ring
    _ = _ := by rw [CIVRawDriftWeakLimit.limitPairing_eq_sum, Finset.mul_sum]; simp only [mul_assoc]

theorem prelimitPairing_zero {Φ : (ℝ × LiftSpace) → ℝ} {p : ℝ × LiftSpace}
    (hp : p ∉ tsupport Φ) (B W Q : Profile) : prelimitPairing B W Q Φ p = 0 :=
  pairing_zero hp _ _ _

theorem limitPairing_zero {T : ℝ} {Φ : (ℝ × LiftSpace) → ℝ} {p : ℝ × LiftSpace}
    (hp : p ∉ tsupport Φ) (q : C(AncientDomain T, ℝ))
    (a : Option Coordinate → (ℝ × LiftSpace) → ℝ) : limitPairing q a Φ p = 0 :=
  pairing_zero hp _ _ _

private theorem bound_on_compact {K : Set (ℝ × LiftSpace)} (hK : IsCompact K)
    {f : (ℝ × LiftSpace) → ℝ} (hf : Continuous f) :
    ∃ L : ℝ≥0, ∀ p ∈ K, |f p| ≤ L := by
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨L.toNNReal, ?_⟩
  intro p hp
  have hh : |f p| ≤ L := by simpa only [Real.norm_eq_abs] using hL p hp
  exact hh.trans (Real.le_coe_toNNReal L)

/-- Actual strong scalar convergence and the already constructed joint
products pass every surviving term. Bounds need hold only eventually,
and compact sets may meet the axis. -/
theorem tendsto_pairing {B W Q : ℕ → Profile}
    (hB : ∀ n, Continuous (B n)) (hW : ∀ n, Continuous (W n))
    (hQ : ∀ n, ContDiff ℝ ∞ (Q n)) {T : ℝ} {q : C(AncientDomain T, ℝ)} {σ : ℕ → ℕ}
    (hσ : StrictMono σ)
    (hlim : ∀ S, IsCompact S →
      TendstoUniformlyOn (fun n p => rawLift (Q (σ n)) p.1) q atTop S)
    {K : Set (ℝ × LiftSpace)} (hK : IsCompact K) (hKT : ∀ p ∈ K, p.1 ≤ T)
    (M : ℝ≥0) (hq : ∀ᶠ n in atTop, ∀ p ∈ K, |rawLift (Q n) p| ≤ M)
    {a : Option Coordinate → (ℝ × LiftSpace) → ℝ}
    (ha : ∀ i, MemLp (a i) 2 (volume.restrict K))
    (hprod : ∀ i (φ : (ℝ × LiftSpace) → ℝ) (L : ℝ≥0),
      AEStronglyMeasurable φ (volume.restrict K) →
      (∀ᵐ p ∂volume.restrict K, |φ p| ≤ L) →
      Tendsto (fun n => ∫ p in K, rawLift (Q (σ n)) p *
        observation (B (σ n)) (W (σ n)) i p * φ p) atTop
        (𝓝 (∫ p in K, zeroExtension q p * a i p * φ p)))
    {Φ : (ℝ × LiftSpace) → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) :
    IntegrableOn (limitPairing q a Φ) K ∧
      Tendsto (fun n => ∫ p in K, prelimitPairing (B (σ n)) (W (σ n)) (Q (σ n)) Φ p)
        atTop (𝓝 (∫ p in K, limitPairing q a Φ p)) := by
  have hq2 := CIVRawScalarAxisLimit.memLp_zeroExtension hσ hlim hK hKT M hq
  have hlin2 : MemLp (linearWeight Φ) 2 (volume.restrict K) :=
    ((linearWeight_smooth hΦ).continuous.memLp_of_hasCompactSupport (linearWeight_compact hc)).restrict K
  have hlinpost : IntegrableOn (fun p => zeroExtension q p * linearWeight Φ p) K :=
    hq2.integrable_mul hlin2
  obtain ⟨L, hL⟩ := bound_on_compact hK (linearWeight_smooth hΦ).continuous
  have hLb : ∀ᵐ p ∂volume.restrict K, |linearWeight Φ p| ≤ L := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
    exact hL p hp
  have hlin := (CIVRawScalarProductLimit.tendsto_observation_product_L2 hQ hσ hlim hK hKT M L hq
    (fun _ => (linearWeight_smooth hΦ).continuous.aestronglyMeasurable)
    (fun _ => hLb) (linearWeight_smooth hΦ).continuous.aestronglyMeasurable hLb
    (fun _ _ => tendsto_const_nhds)).2
  choose A hA using fun i => bound_on_compact hK (weight_continuous (hΦ.of_le (by simp)) i)
  have hAb (i : Option Coordinate) : ∀ᵐ p ∂volume.restrict K, |weight Φ i p| ≤ A i := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
    exact hA i p hp
  have hpost (i : Option Coordinate) :
      IntegrableOn (fun p => zeroExtension q p * a i p * weight Φ i p) K := by
    apply (hq2.integrable_mul (ha i)).mul_bdd
      (weight_continuous (hΦ.of_le (by simp)) i).aestronglyMeasurable
    simpa only [Real.norm_eq_abs] using hAb i
  have hpre (n : ℕ) (i : Option Coordinate) : IntegrableOn
      (fun p => rawLift (Q (σ n)) p * observation (B (σ n)) (W (σ n)) i p * weight Φ i p) K :=
    (((rawLift_continuous (hQ (σ n)).continuous).mul
      (observation_continuous (hB (σ n)) (hW (σ n)) i)).mul
      (weight_continuous (hΦ.of_le (by simp)) i)).continuousOn.integrableOn_compact hK
  have hlinpre (n : ℕ) : IntegrableOn (fun p => rawLift (Q (σ n)) p * linearWeight Φ p) K :=
    ((rawLift_continuous (hQ (σ n)).continuous).mul
      (linearWeight_smooth hΦ).continuous).continuousOn.integrableOn_compact hK
  have hi : IntegrableOn (limitPairing q a Φ) K := by
    have he : limitPairing q a Φ = fun p => zeroExtension q p * linearWeight Φ p +
        ∑ i : Option Coordinate, zeroExtension q p * a i p * weight Φ i p :=
      funext (limitPairing_eq_sum q a Φ)
    rw [he]
    exact hlinpost.add (integrable_finsetSum Finset.univ (fun i _ => hpost i))
  have hepre (n : ℕ) : (∫ p in K, prelimitPairing (B (σ n)) (W (σ n)) (Q (σ n)) Φ p) =
      (∫ p in K, rawLift (Q (σ n)) p * linearWeight Φ p) +
        ∑ i : Option Coordinate, ∫ p in K, rawLift (Q (σ n)) p *
          observation (B (σ n)) (W (σ n)) i p * weight Φ i p := by
    simp_rw [prelimitPairing_eq_sum]
    rw [integral_add (hlinpre n) (integrable_finsetSum Finset.univ (fun i _ => hpre n i))]
    rw [integral_finsetSum Finset.univ (fun i _ => hpre n i)]
  have hepost : (∫ p in K, limitPairing q a Φ p) =
      (∫ p in K, zeroExtension q p * linearWeight Φ p) +
        ∑ i : Option Coordinate, ∫ p in K, zeroExtension q p * a i p * weight Φ i p := by
    simp_rw [limitPairing_eq_sum]
    rw [integral_add hlinpost (integrable_finsetSum Finset.univ (fun i _ => hpost i))]
    rw [integral_finsetSum Finset.univ (fun i _ => hpost i)]
  refine ⟨hi, ?_⟩
  simp_rw [hepre, hepost]
  exact hlin.add (tendsto_finsetSum Finset.univ (fun i _ => hprod i (weight Φ i) (A i)
    (weight_continuous (hΦ.of_le (by simp)) i).aestronglyMeasurable (hAb i)))

/-- Vanishing actual prelimit residuals identify the same scalar's
partially diffusive limiting equation. This consumes, rather than assumes,
the strong/weak product passage. -/
theorem integral_eq_zero_of_residual {B W Q : ℕ → Profile}
    (hB : ∀ n, Continuous (B n)) (hW : ∀ n, Continuous (W n))
    (hQ : ∀ n, ContDiff ℝ ∞ (Q n)) {T : ℝ} {q : C(AncientDomain T, ℝ)} {σ : ℕ → ℕ}
    (hσ : StrictMono σ)
    (hlim : ∀ S, IsCompact S →
      TendstoUniformlyOn (fun n p => rawLift (Q (σ n)) p.1) q atTop S)
    {K : Set (ℝ × LiftSpace)} (hK : IsCompact K) (hKT : ∀ p ∈ K, p.1 ≤ T)
    (M : ℝ≥0) (hq : ∀ᶠ n in atTop, ∀ p ∈ K, |rawLift (Q n) p| ≤ M)
    {a : Option Coordinate → (ℝ × LiftSpace) → ℝ}
    (ha : ∀ i, MemLp (a i) 2 (volume.restrict K))
    (hprod : ∀ i (φ : (ℝ × LiftSpace) → ℝ) (L : ℝ≥0),
      AEStronglyMeasurable φ (volume.restrict K) →
      (∀ᵐ p ∂volume.restrict K, |φ p| ≤ L) →
      Tendsto (fun n => ∫ p in K, rawLift (Q (σ n)) p *
        observation (B (σ n)) (W (σ n)) i p * φ p) atTop
        (𝓝 (∫ p in K, zeroExtension q p * a i p * φ p)))
    {Φ : (ℝ × LiftSpace) → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ)
    (hs : tsupport Φ ⊆ K)
    (hres : Tendsto (fun n => ∫ p, prelimitPairing (B n) (W n) (Q n) Φ p) atTop (𝓝 0)) :
    Integrable (limitPairing q a Φ) volume ∧ (∫ p, limitPairing q a Φ p) = 0 := by
  have hp := tendsto_pairing hB hW hQ hσ hlim hK hKT M hq ha hprod hΦ hc
  have hcompl (p : ℝ × LiftSpace) (hp : p ∉ K) : p ∉ tsupport Φ := fun hx => hp (hs hx)
  have hpre (n : ℕ) : (∫ p in K, prelimitPairing (B (σ n)) (W (σ n)) (Q (σ n)) Φ p) =
      ∫ p, prelimitPairing (B (σ n)) (W (σ n)) (Q (σ n)) Φ p :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun p hp => prelimitPairing_zero (hcompl p hp) _ _ _)
  have ht0 : Tendsto (fun n => ∫ p in K,
      prelimitPairing (B (σ n)) (W (σ n)) (Q (σ n)) Φ p) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hpre] using hres.comp hσ.tendsto_atTop
  have he := tendsto_nhds_unique hp.2 ht0
  refine ⟨hp.1.integrable_of_forall_notMem_eq_zero
    (fun p hp => limitPairing_zero (hcompl p hp) q a), ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := K) (fun p hp => limitPairing_zero (hcompl p hp) q a)]
  exact he

end Mettapedia.FluidDynamics.NavierStokes.CIVRawScalarWeakLimit
