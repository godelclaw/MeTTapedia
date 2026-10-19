import MettapediaNS.CIVRawDerivativeCompactness

/-!
# The derivative matrix of the same extracted raw drift

Actual coordinate and derivative observations satisfy integration by
parts before extraction. Joint weak convergence passes that identity
to the existing drift and a newly constructed derivative matrix. Raw
coordinate lifts need not be globally classically smooth at the axis.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRawDerivativeLimit

open Set Filter Function MeasureTheory
open _root_.NavierStokes.AxisymmetricFields (Profile)
open CIVPotentialLift CIVPartialDiffusion CIVRawScalarSources CIVRawLiftEquation
open CIVRawDerivativeObservations CIVActualLiftBounds
open CIVDriftCompactness (Coordinate coordinate direction)
open scoped Topology ContDiff NNReal

/-- The actual prelimit row identity passes to the SAME coordinate and
derivative limits. Integrability of both limiting summands is concluded. -/
theorem identity_of_weak_limits {B W : ℕ → Profile}
    (hB : ∀ n, ContDiff ℝ ∞ (B n)) (hW : ∀ n, ContDiff ℝ ∞ (W n))
    {K : Set (ℝ × LiftSpace)} {σ : ℕ → ℕ}
    {a : Option Coordinate → (ℝ × LiftSpace) → ℝ}
    {g : Coordinate → Coordinate → (ℝ × LiftSpace) → ℝ}
    (ha : ∀ i, MemLp (a (some i)) 2 (volume.restrict K))
    (hg : ∀ i j, MemLp (g i j) 2 (volume.restrict K))
    (hwa : ∀ i w, MemLp w 2 (volume.restrict K) →
      Tendsto (fun n => ∫ p in K, CIVRawDriftCompactness.observation
        (B (σ n)) (W (σ n)) (some i) p * w p) atTop (𝓝 (∫ p in K, a (some i) p * w p)))
    (hwg : ∀ i j w, MemLp w 2 (volume.restrict K) →
      Tendsto (fun n => ∫ p in K, observation (B (σ n)) (W (σ n)) i j p * w p)
        atTop (𝓝 (∫ p in K, g i j p * w p)))
    (i j : Coordinate) {Φ : (ℝ × LiftSpace) → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) (hs : tsupport Φ ⊆ K) :
    IntegrableOn (fun p => a (some i) p * directional (direction j) Φ p) K ∧
      IntegrableOn (fun p => g i j p * Φ p) K ∧
      (∫ p in K, a (some i) p * directional (direction j) Φ p) =
        -(∫ p in K, g i j p * Φ p) := by
  have hDΦ : MemLp (directional (direction j) Φ) 2 (volume.restrict K) :=
    ((directional_smooth hΦ _).continuous.memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ (direction j))).restrict K
  have hΦ2 : MemLp Φ 2 (volume.restrict K) :=
    (hΦ.continuous.memLp_of_hasCompactSupport hc).restrict K
  have hp := (hwa i (directional (direction j) Φ) hDΦ).add (hwg i j Φ hΦ2)
  have he (n : ℕ) :
      (∫ p in K, CIVRawDriftCompactness.observation (B (σ n)) (W (σ n)) (some i) p *
        directional (direction j) Φ p) +
      (∫ p in K, observation (B (σ n)) (W (σ n)) i j p * Φ p) = 0 := by
    have hi1 : Integrable (fun p => coordinate i (rawDrift (B (σ n)) (W (σ n)) p) *
        directional (direction j) Φ p) volume :=
      (((coordinate i).continuous.comp
        (rawDrift_continuous (hB (σ n)).continuous (hW (σ n)).continuous)).mul
        (directional_smooth hΦ _).continuous).integrable_of_hasCompactSupport
          (hc.fderiv_apply ℝ (direction j)).mul_left
    have hid := CIVRawDerivativeWeak.integral_eq_zero (hB (σ n)) (hW (σ n)) i j hΦ hc
    have hi2 : Integrable (fun p => observation (B (σ n)) (W (σ n)) i j p * Φ p) volume := by
      have hh := hid.1.sub hi1
      convert hh using 1
      funext p
      simp only [Pi.sub_apply, CIVRawDerivativeWeak.pairing, add_sub_cancel_left]
    change (∫ p in K, coordinate i (rawDrift (B (σ n)) (W (σ n)) p) *
      directional (direction j) Φ p) +
      (∫ p in K, observation (B (σ n)) (W (σ n)) i j p * Φ p) = 0
    rw [← integral_add hi1.integrableOn hi2.integrableOn]
    change (∫ p in K, CIVRawDerivativeWeak.pairing (B (σ n)) (W (σ n)) i j Φ p) = 0
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp =>
      CIVRawDerivativeWeak.pairing_zero (fun hx => hp (hs hx)) _ _ _ _)]
    exact hid.2
  have hz : (∫ p in K, a (some i) p * directional (direction j) Φ p) +
      (∫ p in K, g i j p * Φ p) = 0 :=
    tendsto_nhds_unique hp (by simpa only [he] using tendsto_const_nhds)
  exact ⟨(ha i).integrable_mul hDΦ, (hg i j).integrable_mul hΦ2, by linarith⟩

/-- A refinement constructs the derivative matrix of an already
identified weak drift. Its values are retained; only the sequence is
refined. The true row identities are derived from the actual prelimit
calculus, not postulated for an independent matrix. -/
theorem exists_refinement_with_derivatives {B W : ℕ → Profile}
    (hB : ∀ n, ContDiff ℝ ∞ (B n)) (hW : ∀ n, ContDiff ℝ ∞ (W n))
    (K : ℕ → Set (ℝ × LiftSpace)) (hK : ∀ k, IsCompact (K k)) (C : ℕ → ℝ≥0)
    (hb : ∀ k, ∀ᶠ n in atTop, ∀ p ∈ K k, ∀ i j,
      |observation (B n) (W n) i j p| ≤ C k)
    (τ : ℕ → ℕ) (hτ : StrictMono τ)
    {a : Option Coordinate → (ℝ × LiftSpace) → ℝ}
    (ha : ∀ k i, MemLp (a (some i)) 2 (volume.restrict (K k)))
    (hwa : ∀ k i w, MemLp w 2 (volume.restrict (K k)) →
      Tendsto (fun n => ∫ p in K k, CIVRawDriftCompactness.observation
        (B (τ n)) (W (τ n)) (some i) p * w p) atTop (𝓝 (∫ p in K k, a (some i) p * w p))) :
    ∃ g : Coordinate → Coordinate → (ℝ × LiftSpace) → ℝ,
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ i j, Measurable (g i j)) ∧
      (∀ k i j, MemLp (g i j) 2 (volume.restrict (K k))) ∧
      (∀ k i j, ∀ᵐ p ∂volume.restrict (K k), |g i j p| ≤ C k) ∧
      (∀ k i j w, MemLp w 2 (volume.restrict (K k)) →
        Tendsto (fun n => ∫ p in K k, observation (B (τ (σ n))) (W (τ (σ n))) i j p * w p)
          atTop (𝓝 (∫ p in K k, g i j p * w p))) ∧
      ∀ k i j (Φ : (ℝ × LiftSpace) → ℝ), ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
        tsupport Φ ⊆ K k →
        IntegrableOn (fun p => a (some i) p * directional (direction j) Φ p) (K k) ∧
          IntegrableOn (fun p => g i j p * Φ p) (K k) ∧
          (∫ p in K k, a (some i) p * directional (direction j) Φ p) =
            -(∫ p in K k, g i j p * Φ p) := by
  obtain ⟨g, σ, hσ, hgm, hg, hgb, hwg⟩ :=
    CIVRawDerivativeCompactness.exists_subsequence_eventual hB hW K hK C hb τ hτ
  refine ⟨g, σ, hσ, hgm, hg, hgb, hwg, ?_⟩
  intro k i j Φ hΦ hc hs
  apply identity_of_weak_limits hB hW (ha k) (hg k) _ (hwg k) i j hΦ hc hs
  intro l w hwm
  simpa only [Function.comp_def] using (hwa k l w hwm).comp hσ.tendsto_atTop

end Mettapedia.FluidDynamics.NavierStokes.CIVRawDerivativeLimit
