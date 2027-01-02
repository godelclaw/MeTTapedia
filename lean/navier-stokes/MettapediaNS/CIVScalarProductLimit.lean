import MettapediaNS.CIVScalarAxisLimit

/-!
# Products of the actual scalar with weakly converging observations

Strong local scalar convergence pays the error against any uniformly
bounded observable, while weak convergence handles its pairing with the
fixed limiting scalar. This applies to drift and divergence observations
in the adjoint equation. Extracting their weak limits and identifying
their spatial derivatives remain separate obligations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVScalarProductLimit

open Set Function Filter MeasureTheory
open CIVPotentialLift CIVScalarCompactness CIVScalarAxisLimit
open _root_.NavierStokes.AxisymmetricFields (Profile)
open scoped Topology ContDiff NNReal

theorem pairing_of_strong {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u a : ℕ → X → ℝ} {v b : X → ℝ} (C : ℝ≥0)
    (hu : ∀ n, Integrable (u n) μ) (hv : Integrable v μ)
    (ha : ∀ n, AEStronglyMeasurable (a n) μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, |a n x| ≤ C)
    (hstrong : Tendsto (fun n => ∫ x, |u n x - v x| ∂μ) atTop (𝓝 0))
    (hweak : Tendsto (fun n => ∫ x, v x * a n x ∂μ) atTop (𝓝 (∫ x, v x * b x ∂μ))) :
    Tendsto (fun n => ∫ x, u n x * a n x ∂μ) atTop (𝓝 (∫ x, v x * b x ∂μ)) := by
  have herror : Tendsto (fun n => ∫ x, (u n x - v x) * a n x ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hstrong.const_mul (C : ℝ))
    filter_upwards [] with n
    have hdom := ((hu n).sub hv).norm.const_mul (C : ℝ)
    have hbound : ∀ᵐ x ∂μ, ‖(u n x - v x) * a n x‖ ≤ C * ‖u n x - v x‖ := by
      filter_upwards [hb n] with x hx
      rw [norm_mul, Real.norm_eq_abs (a n x), mul_comm (C : ℝ)]
      exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    simpa only [integral_const_mul, Real.norm_eq_abs, Pi.sub_apply] using
      norm_integral_le_of_norm_le hdom hbound
  have heq (n : ℕ) : (∫ x, u n x * a n x ∂μ) =
      (∫ x, (u n x - v x) * a n x ∂μ) + (∫ x, v x * a n x ∂μ) := by
    have hab : ∀ᵐ x ∂μ, ‖a n x‖ ≤ (C : ℝ) := by simpa only [Real.norm_eq_abs] using hb n
    have hi : Integrable (fun x => (u n x - v x) * a n x) μ :=
      ((hu n).sub hv).mul_bdd (ha n) hab
    rw [← integral_add hi (hv.mul_bdd (ha n) hab)]
    congr 1
    funext x
    ring
  simp_rw [heq]
  simpa only [zero_add] using herror.add hweak

/-- The extracted potential vorticity can be paired with a weakly
converging bounded observation, even on compact sets crossing the axis.
Weak observation convergence is stated against all integrable tests;
the required strong scalar convergence is derived from the actual fields. -/
theorem tendsto_observation_product {T : ℝ} {Q : ℕ → Profile}
    (hQ : ∀ n, ContDiff ℝ ∞ (Q n)) {q : C(AncientDomain T, ℝ)} {σ : ℕ → ℕ}
    (hlim : ∀ K, IsCompact K →
      TendstoUniformlyOn (fun n p => lift (Q (σ n)) p.1.1 p.1.2) q atTop K)
    {K : Set (ℝ × LiftSpace)} (hK : IsCompact K) (hKT : ∀ p ∈ K, p.1 ≤ T)
    (M C : ℝ≥0) (hq : ∀ n p, p ∈ K → |lift (Q n) p.1 p.2| ≤ M)
    {a : ℕ → (ℝ × LiftSpace) → ℝ} {b : (ℝ × LiftSpace) → ℝ}
    (ha : ∀ n, AEStronglyMeasurable (a n) (volume.restrict K))
    (hab : ∀ n, ∀ᵐ p ∂volume.restrict K, |a n p| ≤ C)
    (hb : AEStronglyMeasurable b (volume.restrict K))
    (hbb : ∀ᵐ p ∂volume.restrict K, |b p| ≤ C)
    (hweak : ∀ v : (ℝ × LiftSpace) → ℝ, IntegrableOn v K →
      Tendsto (fun n => ∫ p in K, v p * a (σ n) p) atTop (𝓝 (∫ p in K, v p * b p))) :
    IntegrableOn (fun p => zeroExtension q p * b p) K ∧
    Tendsto (fun n => ∫ p in K, lift (Q (σ n)) p.1 p.2 * a (σ n) p)
      atTop (𝓝 (∫ p in K, zeroExtension q p * b p)) := by
  have hi := integrable_zeroExtension hQ hlim hK hKT M hq
  refine ⟨hi.mul_bdd hb (by simpa only [Real.norm_eq_abs] using hbb), ?_⟩
  apply pairing_of_strong C
    (fun n => (lift_smooth (hQ (σ n))).continuous.continuousOn.integrableOn_compact hK)
    hi (fun n => ha (σ n)) (fun n => hab (σ n))
  · simpa only [pow_one, Function.uncurry] using!
      tendsto_integral_pow_error hQ hlim hK hKT M hq 1 (by norm_num)
  · exact hweak (zeroExtension q) hi

/-- Weak L2 observation limits suffice for the actual scalar product.
The limiting scalar is an L2 test by its retained local bound. This
consumer therefore applies directly to Hilbert-space weak extraction. -/
theorem tendsto_observation_product_L2 {T : ℝ} {Q : ℕ → Profile}
    (hQ : ∀ n, ContDiff ℝ ∞ (Q n)) {q : C(AncientDomain T, ℝ)} {σ : ℕ → ℕ}
    (hlim : ∀ K, IsCompact K →
      TendstoUniformlyOn (fun n p => lift (Q (σ n)) p.1.1 p.1.2) q atTop K)
    {K : Set (ℝ × LiftSpace)} (hK : IsCompact K) (hKT : ∀ p ∈ K, p.1 ≤ T)
    (M C : ℝ≥0) (hq : ∀ n p, p ∈ K → |lift (Q n) p.1 p.2| ≤ M)
    {a : ℕ → (ℝ × LiftSpace) → ℝ} {b : (ℝ × LiftSpace) → ℝ}
    (ha : ∀ n, AEStronglyMeasurable (a n) (volume.restrict K))
    (hab : ∀ n, ∀ᵐ p ∂volume.restrict K, |a n p| ≤ C)
    (hb : AEStronglyMeasurable b (volume.restrict K))
    (hbb : ∀ᵐ p ∂volume.restrict K, |b p| ≤ C)
    (hweak : ∀ v : (ℝ × LiftSpace) → ℝ, MemLp v 2 (volume.restrict K) →
      Tendsto (fun n => ∫ p in K, v p * a (σ n) p) atTop (𝓝 (∫ p in K, v p * b p))) :
    IntegrableOn (fun p => zeroExtension q p * b p) K ∧
    Tendsto (fun n => ∫ p in K, lift (Q (σ n)) p.1 p.2 * a (σ n) p)
      atTop (𝓝 (∫ p in K, zeroExtension q p * b p)) := by
  have hi := integrable_zeroExtension hQ hlim hK hKT M hq
  refine ⟨hi.mul_bdd hb (by simpa only [Real.norm_eq_abs] using hbb), ?_⟩
  apply pairing_of_strong C
    (fun n => (lift_smooth (hQ (σ n))).continuous.continuousOn.integrableOn_compact hK)
    hi (fun n => ha (σ n)) (fun n => hab (σ n))
  · simpa only [pow_one, Function.uncurry] using!
      tendsto_integral_pow_error hQ hlim hK hKT M hq 1 (by norm_num)
  · exact hweak (zeroExtension q) (memLp_zeroExtension hQ hlim hK hKT M hq)

/-- Bounded test weights can be retained in the scalar--observation
product passage. Compact smooth test derivatives in the adjoint PDE are
instances of these weights. No upgrade from weak L2 to weak-star
convergence is needed. -/
theorem tendsto_weighted_observation_product_L2 {T : ℝ} {Q : ℕ → Profile}
    (hQ : ∀ n, ContDiff ℝ ∞ (Q n)) {q : C(AncientDomain T, ℝ)} {σ : ℕ → ℕ}
    (hlim : ∀ K, IsCompact K →
      TendstoUniformlyOn (fun n p => lift (Q (σ n)) p.1.1 p.1.2) q atTop K)
    {K : Set (ℝ × LiftSpace)} (hK : IsCompact K) (hKT : ∀ p ∈ K, p.1 ≤ T)
    (M C L : ℝ≥0) (hq : ∀ n p, p ∈ K → |lift (Q n) p.1 p.2| ≤ M)
    {a : ℕ → (ℝ × LiftSpace) → ℝ} {b φ : (ℝ × LiftSpace) → ℝ}
    (ha : ∀ n, AEStronglyMeasurable (a n) (volume.restrict K))
    (hab : ∀ n, ∀ᵐ p ∂volume.restrict K, |a n p| ≤ C)
    (hb : AEStronglyMeasurable b (volume.restrict K))
    (hbb : ∀ᵐ p ∂volume.restrict K, |b p| ≤ C)
    (hφ : AEStronglyMeasurable φ (volume.restrict K))
    (hφb : ∀ᵐ p ∂volume.restrict K, |φ p| ≤ L)
    (hweak : ∀ v : (ℝ × LiftSpace) → ℝ, MemLp v 2 (volume.restrict K) →
      Tendsto (fun n => ∫ p in K, v p * a (σ n) p) atTop (𝓝 (∫ p in K, v p * b p))) :
    Tendsto (fun n => ∫ p in K, lift (Q (σ n)) p.1 p.2 * a (σ n) p * φ p)
      atTop (𝓝 (∫ p in K, zeroExtension q p * b p * φ p)) := by
  have hab' (n : ℕ) : ∀ᵐ p ∂volume.restrict K, |a n p * φ p| ≤ (C * L : ℝ≥0) := by
    filter_upwards [hab n, hφb] with p hp hfp
    rw [abs_mul, NNReal.coe_mul]
    exact mul_le_mul hp hfp (abs_nonneg _) C.coe_nonneg
  have hbb' : ∀ᵐ p ∂volume.restrict K, |b p * φ p| ≤ (C * L : ℝ≥0) := by
    filter_upwards [hbb, hφb] with p hp hfp
    rw [abs_mul, NNReal.coe_mul]
    exact mul_le_mul hp hfp (abs_nonneg _) C.coe_nonneg
  have hp := tendsto_observation_product_L2 hQ hlim hK hKT M (C * L) hq
    (fun n => (ha n).mul hφ) hab' (hb.mul hφ) hbb' (fun v hv => by
      have hmem : MemLp (fun p => v p * φ p) 2 (volume.restrict K) := by
        apply (hv.norm.const_mul (L : ℝ)).mono' (hv.aestronglyMeasurable.mul hφ)
        filter_upwards [hφb] with p hfp
        simpa only [Pi.mul_apply, norm_mul, Real.norm_eq_abs, mul_comm] using
          mul_le_mul_of_nonneg_left hfp (abs_nonneg (v p))
      simpa only [Pi.mul_apply, mul_assoc, mul_comm, mul_left_comm] using
        hweak (fun p => v p * φ p) hmem)
  simpa only [Pi.mul_apply, mul_assoc] using hp.2

end Mettapedia.FluidDynamics.NavierStokes.CIVScalarProductLimit
