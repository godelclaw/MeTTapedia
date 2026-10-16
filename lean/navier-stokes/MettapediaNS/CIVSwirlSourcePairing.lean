import MettapediaNS.CIVLiftedSwirlSource
import MettapediaNS.CIVPartialDiffusion

/-!
# Vanishing of the axial swirl source against actual tests

The source in the rescaled potential-vorticity equation is `∂Z(S²/R²)`.
Its action on a test is `-∫ (S²/R²) ∂Z φ`. The local L1 estimate in
`CIVLiftedSwirlSource` makes this signed pairing tend to zero, even when
the rescaled swirl has polynomial growth. Integrability of the actual
pairings is derived as well. No pointwise bound on the source derivative
or convergence of that derivative is assumed.

The integral estimate permits any finite parameter measure. Its
distributional interpretation uses Lebesgue measure restricted to a
working cylinder and tests supported inside that cylinder.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVSwirlSourcePairing

open Set Filter MeasureTheory Metric Function
open CIVLiftedSwirlSource CIVPartialDiffusion
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]
  {A : Type*} [MeasurableSpace A] {ρ : Measure A} [IsFiniteMeasure ρ]

/-- Bounded measurable tests preserve integrability and annihilate the
source in the limit. The sign is that of a distributional derivative. -/
theorem bounded_test_source_pairing_tendsto_zero (hdim : Module.finrank ℝ E = 4)
    {S : ℕ → A → ℝ → ℝ} {ε : ℕ → ℝ} {K D L h p M : ℝ}
    (hSm : ∀ n, Measurable (uncurry (S n)))
    (hε : Tendsto ε atTop (𝓝[>] 0))
    (hK : 0 < K) (hD : 0 < D) (hL : 0 < L) (hh : 0 < h)
    (hb : ∀ᶠ n in atTop, ∀ᵐ a ∂ρ, Continuous (S n a) ∧
      (∀ r ∈ Icc 0 L, |S n a r| ≤ K * (ε n) ^ p) ∧
      (∀ r ∈ Icc 0 L, |r * S n a r| ≤ D * (ε n) ^ h))
    {ψ : A × E → ℝ} (hψ : Measurable ψ)
    (hψb : ∀ y, |ψ y| ≤ M) :
    (∀ᶠ n in atTop, Integrable (fun y : A × E => liftedSource (S n y.1) y.2 * ψ y)
      (ρ.prod (μ.restrict (ball 0 L)))) ∧
    Tendsto (fun n => -(∫ y : A × E, liftedSource (S n y.1) y.2 * ψ y
      ∂ρ.prod (μ.restrict (ball 0 L)))) atTop (𝓝 0) := by
  have hi : ∀ᶠ n in atTop, Integrable
      (fun y : A × E => liftedSource (S n y.1) y.2) (ρ.prod (μ.restrict (ball 0 L))) := by
    filter_upwards [hb, hε.eventually self_mem_nhdsWithin] with n hn hnpos
    exact integrable_cylinder_source hdim (hSm n)
      (mul_pos hK (Real.rpow_pos_of_pos hnpos p))
      (mul_pos hD (Real.rpow_pos_of_pos hnpos h)) hL.le hn
  have hbound (n : ℕ) (y : A × E) :
      ‖liftedSource (S n y.1) y.2 * ψ y‖ ≤ M * ‖liftedSource (S n y.1) y.2‖ := by
    rw [norm_mul, Real.norm_eq_abs (ψ y), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hψb y) (norm_nonneg _)
  constructor
  · filter_upwards [hi] with n hn
    apply (hn.norm.const_mul M).mono'
      (((measurable_liftedSource (hSm n)).mul hψ).aestronglyMeasurable)
    exact Eventually.of_forall (hbound n)
  · have hlim := (cylinder_source_tendsto_zero (μ := μ) hdim hSm hε hK hD hL hh hb).const_mul M
    simp only [mul_zero] at hlim
    apply squeeze_zero_norm' ?_ hlim
    filter_upwards [hi] with n hn
    rw [norm_neg]
    simpa only [integral_const_mul] using
      norm_integral_le_of_norm_le (hn.norm.const_mul M) (Eventually.of_forall (hbound n))

/-- The actual axial derivative of a compact smooth space-time test
receives no limiting swirl source. Parameters are `(time, axial position)`;
the remaining factor is the four-dimensional radial lift. -/
theorem axial_test_source_pairing_tendsto_zero (hdim : Module.finrank ℝ E = 4)
    {ρ : Measure (ℝ × ℝ)} [IsFiniteMeasure ρ]
    {S : ℕ → (ℝ × ℝ) → ℝ → ℝ} {ε : ℕ → ℝ} {K D L h p : ℝ}
    (hSm : ∀ n, Measurable (uncurry (S n)))
    (hε : Tendsto ε atTop (𝓝[>] 0))
    (hK : 0 < K) (hD : 0 < D) (hL : 0 < L) (hh : 0 < h)
    (hb : ∀ᶠ n in atTop, ∀ᵐ a ∂ρ, Continuous (S n a) ∧
      (∀ r ∈ Icc 0 L, |S n a r| ≤ K * (ε n) ^ p) ∧
      (∀ r ∈ Icc 0 L, |r * S n a r| ≤ D * (ε n) ^ h))
    {φ : (ℝ × ℝ) × E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∀ᶠ n in atTop, Integrable (fun y => liftedSource (S n y.1) y.2 *
      fderiv ℝ φ y ((0, 1), (0 : E))) (ρ.prod (μ.restrict (ball 0 L)))) ∧
    Tendsto (fun n => -(∫ y, liftedSource (S n y.1) y.2 *
      fderiv ℝ φ y ((0, 1), (0 : E)) ∂ρ.prod (μ.restrict (ball 0 L))))
      atTop (𝓝 0) := by
  have hψ := (directional_smooth hφ ((0, 1), (0 : E))).continuous
  obtain ⟨M, hM⟩ := (directional_compact hc ((0, 1), (0 : E))).exists_bound_of_continuous hψ
  apply bounded_test_source_pairing_tendsto_zero hdim hSm hε hK hD hL hh hb
    hψ.measurable (M := M)
  intro y
  exact hM y

end Mettapedia.FluidDynamics.NavierStokes.CIVSwirlSourcePairing
