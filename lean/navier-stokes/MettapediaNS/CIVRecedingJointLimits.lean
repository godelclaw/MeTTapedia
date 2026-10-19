import MettapediaNS.CIVRecedingDriftCompactness
import MettapediaNS.CIVRecedingScalarProducts

/-!
# Joint actual receding scalar, drift and derivative limits

One refinement of the scalar subsequence retains all six actual drift
observations, their derivative identities and their scalar products.
Every source bound is derived from the same original-fluid agreement
data. Finite early representatives need not satisfy an ancient equation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRecedingJointLimits

open Set Filter Function MeasureTheory
open _root_.NavierStokes.ProblemStatement
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open CIVCirculation CIVComponentRescaling CIVPartialDiffusion CIVRecedingGeometry
open CIVRecedingActual CIVRecedingPrices CIVRecedingDriftCompactness
open CIVRecedingScalarCompactness CIVRecedingScalarProducts
open CIVActualScalarLipschitz
open scoped Topology ContDiff NNReal

/-- Every compact cylinder has the original sharp eventual observation
bound. This bound is independent of the particular extracted subsequence. -/
theorem eventual_observation_bound
    {u : VelocityField} {G : ℕ → VelocityField} {ℓ a c : ℕ → ℝ} {r C h ε T : ℝ}
    (hℓ : ∀ n, 0 < ℓ n) (hT : T < 0)
    (hsource : ∀ A L b : ℝ, 0 < b → ∀ᶠ n in atTop,
      ∀ t ∈ Icc (-A) (-b), ∀ x ∈ window L,
        SampleData u (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n) r C h b ε t x)
    (k : ℕ) (i : Observation) :
    ∀ᶠ n in atTop, ∀ p ∈ cylinder T k,
      |observation (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n) i p| ≤ jetConstant C (-T) := by
  filter_upwards [hsource (((k : ℝ) + 1) - T) ((k : ℝ) + 1) (-T) (neg_pos.mpr hT)]
    with n hn p hp
  apply observation_abs_le_of_source (hℓ n)
  exact hn p.1 (by simpa only [neg_sub, neg_neg] using hp.1) p.2 hp.2

theorem eventual_scalar_bound
    {u : VelocityField} {G : ℕ → VelocityField} {ℓ a c : ℕ → ℝ} {r C h ε T : ℝ}
    (hG : ∀ n, ContDiff ℝ ∞ (G n)) (hℓ : ∀ n, 0 < ℓ n) (hT : T < 0)
    (hsmall : ∀ᶠ n in atTop, ((ℓ n) ^ (2 * h)) ^ 2 ≤ 1)
    (hsource : ∀ A L b : ℝ, 0 < b → ∀ᶠ n in atTop,
      ∀ t ∈ Icc (-A) (-b), ∀ x ∈ window L,
        SampleData u (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n) r C h b ε t x)
    (k : ℕ) :
    ∀ᶠ n in atTop, ∀ p ∈ cylinder T k,
      |actualScalar (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n) p| ≤ 2 * jetConstant C (-T) := by
  filter_upwards [hsource (((k : ℝ) + 1) - T) ((k : ℝ) + 1) (-T) (neg_pos.mpr hT), hsmall]
    with n hn hs p hp
  exact (scalar_first_jet_of_source (hG n) (hℓ n) hs
    (hn p.1 (by simpa only [neg_sub, neg_neg] using hp.1) p.2 hp.2)).1

/-- One source family and ONE refinement supply the drift, its actual
derivative rows and all weighted scalar products on every cylinder. -/
theorem exists_joint_refinement_of_actual_source
    {u : VelocityField} {G : ℕ → VelocityField} {ℓ a c : ℕ → ℝ} {r C h ε T : ℝ}
    (hG : ∀ n, ContDiff ℝ ∞ (G n)) (hℓ : ∀ n, 0 < ℓ n)
    (hC : 0 ≤ C) (hT : T < 0)
    (hsmall : ∀ᶠ n in atTop, ((ℓ n) ^ (2 * h)) ^ 2 ≤ 1)
    (hsource : ∀ A L b : ℝ, 0 < b → ∀ᶠ n in atTop,
      ∀ t ∈ Icc (-A) (-b), ∀ x ∈ window L,
        SampleData u (G n) (ℓ n) ((ℓ n) ^ (2 * h)) (a n) (c n) r C h b ε t x)
    {q : C(AncientDomain T, ℝ)} (τ : ℕ → ℕ) (hτ : StrictMono τ)
    (hlim : ∀ S, IsCompact S → TendstoUniformlyOn
      (fun n p => actualScalar (G (τ n)) (ℓ (τ n)) ((ℓ (τ n)) ^ (2 * h))
        (a (τ n)) (c (τ n)) p.1) q atTop S) :
    ∃ v : Observation → Profile, ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
      (∀ i, Measurable (v i)) ∧
      (∀ k i, MemLp (v i) 2 (volume.restrict (cylinder T k))) ∧
      (∀ k i, ∀ᵐ p ∂volume.restrict (cylinder T k), |v i p| ≤ jetConstant C (-T)) ∧
      (∀ k i w, MemLp w 2 (volume.restrict (cylinder T k)) →
        Tendsto (fun n => ∫ p in cylinder T k,
          observation (G (τ (ρ n))) (ℓ (τ (ρ n))) ((ℓ (τ (ρ n))) ^ (2 * h))
            (a (τ (ρ n))) (c (τ (ρ n))) i p * w p) atTop
          (𝓝 (∫ p in cylinder T k, v i p * w p))) ∧
      (∀ S, IsCompact S → TendstoUniformlyOn
        (fun n p => actualScalar (G (τ (ρ n))) (ℓ (τ (ρ n))) ((ℓ (τ (ρ n))) ^ (2 * h))
          (a (τ (ρ n))) (c (τ (ρ n))) p.1) q atTop S) ∧
      (∀ k i j (φ : Profile), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ cylinder T k →
        (∫ p in cylinder T k, v (i, none) p * directional (spaceDirection j) φ p) =
          -(∫ p in cylinder T k, v (i, some j) p * φ p)) ∧
      ∀ k i (ψ : Profile) (L : ℝ≥0),
        AEStronglyMeasurable ψ (volume.restrict (cylinder T k)) →
        (∀ᵐ p ∂volume.restrict (cylinder T k), |ψ p| ≤ L) →
        Tendsto (fun n => ∫ p in cylinder T k,
          actualScalar (G (τ (ρ n))) (ℓ (τ (ρ n))) ((ℓ (τ (ρ n))) ^ (2 * h))
            (a (τ (ρ n))) (c (τ (ρ n))) p *
          observation (G (τ (ρ n))) (ℓ (τ (ρ n))) ((ℓ (τ (ρ n))) ^ (2 * h))
            (a (τ (ρ n))) (c (τ (ρ n))) i p * ψ p) atTop
          (𝓝 (∫ p in cylinder T k, timeExtension q p * v i p * ψ p)) := by
  obtain ⟨v, ρ, hρ, hvm, hmem, hb, hw⟩ :=
    exists_drift_refinement_of_actual_source hG hℓ hC hT hsource τ hτ
  have hq : ∀ S, IsCompact S → TendstoUniformlyOn
      (fun n p => actualScalar (G (τ (ρ n))) (ℓ (τ (ρ n))) ((ℓ (τ (ρ n))) ^ (2 * h))
        (a (τ (ρ n))) (c (τ (ρ n))) p.1) q atTop S :=
    fun S hs => (hlim S hs).seq_tendstoUniformlyOn ρ hρ.tendsto_atTop
  refine ⟨v, ρ, hρ, hvm, hmem, hb, hw, hq, ?_, ?_⟩
  · intro k i j φ hφ hc hs
    exact derivative_identity_of_joint_limits (G := G) (ℓ := ℓ)
      (δ := fun n => (ℓ n) ^ (2 * h)) (a := a) (c := c)
      (σ := fun n => τ (ρ n)) (v := v) hG (hw k) i j hφ hc hs
  · intro k i ψ L hψ hψb
    have hK := CIVActualScalarLipschitz.jetConstant_nonneg hC (neg_pos.mpr hT)
    let M : ℝ≥0 := ⟨2 * jetConstant C (-T), by positivity⟩
    let B : ℝ≥0 := ⟨jetConstant C (-T), hK⟩
    exact tendsto_weighted_product
      (fun n => (actual_fields_smooth (δ := (ℓ n) ^ (2 * h)) (a := a n) (c := c n)
        (hG n) (hℓ n).ne').1.continuous)
      (fun n => (observation_smooth (hG n) _ _ _ _ i).continuous)
      (hτ.comp hρ) hq (cylinder_compact T k) (fun p hp => cylinder_time_le T k hp)
      M B L (eventual_scalar_bound hG hℓ hT hsmall hsource k)
      (eventual_observation_bound hℓ hT hsource k i) hψ hψb (hw k i)

end Mettapedia.FluidDynamics.NavierStokes.CIVRecedingJointLimits
