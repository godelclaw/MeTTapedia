import Mettapedia.FluidDynamics.NavierStokes.StochasticLagrangian.FourierCoherenceRegularity
import MettapediaNS.PeriodicStochasticCauchyContinuation

/-!
# Normalized vorticity direction and periodic continuation

This module exposes the Lipschitz direction hypothesis of
Constantin–Fefferman directly, restricted to points above a positive
vorticity threshold. It converts that hypothesis to the existing periodic
angular-kernel theorem and reuses its eighth-moment payment and actual
Navier–Stokes continuation. It does not assume Lipschitz control of the
vorticity magnitude, impose coherence at its zeros, or prove that arbitrary
data preserve coherence. The domain here is the periodic three-torus;
the whole-space singular-integral criterion requires its own kernel proof.

Reference: P. Constantin and C. Fefferman, *Direction of vorticity and the
problem of global regularity for the Navier–Stokes equations*, Indiana
Univ. Math. J. 42 (1993), 775–789. The periodic kernel argument is in
`FourierCoherenceRegularity`.
-/

set_option autoImplicit false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.DirectionCoherenceContinuation

open Set PeriodicFourierTriad PancakeCurlOutputTail PancakeBlockReality
  PancakeHigherSobolevWeights PancakeHigherSobolevVelocityRate
  FourierTameContinuation FourierGlobalSolution
  FourierVorticitySupContinuation FourierEighthMomentControl
  PeriodicStochasticCauchyContinuation
  FourierRegularityEquivalence FourierCoherenceRegularity
  Mettapedia.Analysis.EuclideanCrossProduct

local notation "T3" => UnitAddTorus (Fin 3)
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The vorticity direction, extended by zero at zero vorticity. -/
def direction (v : R3) : R3 := ‖v‖⁻¹ • v

theorem norm_direction {v : R3} (hv : v ≠ 0) : ‖direction v‖ = 1 := by
  exact norm_smul_inv_norm hv

theorem norm_smul_direction (v : R3) : ‖v‖ • direction v = v := by
  by_cases hv : v = 0
  · simp [hv, direction]
  · simp [direction, smul_smul, norm_ne_zero_iff.mpr hv]

/-- The sine-angle condition follows from the stronger normalized-direction
increment bound. Only nonzero vorticities are normalized. -/
theorem norm_cross_le_of_direction_sub_le {a b : R3} (ha : a ≠ 0)
    {c : ℝ} (hc : ‖direction a - direction b‖ ≤ c) :
    ‖cross a b‖ ≤ c * ‖a‖ * ‖b‖ := by
  have hcross : cross a b = (‖a‖ * ‖b‖) • cross (direction a) (direction b) := by
    calc
      cross a b = cross (‖a‖ • direction a) (‖b‖ • direction b) := by
        rw [norm_smul_direction, norm_smul_direction]
      _ = _ := by rw [cross_smul_left, cross_smul_right, smul_smul]
  have hangle : ‖cross (direction a) (direction b)‖ ≤ c := by
    rw [show cross (direction a) (direction b) =
      cross (direction a) (direction b - direction a) by
        rw [cross_sub_right, cross_self, sub_zero]]
    calc
      ‖cross (direction a) (direction b - direction a)‖
          ≤ ‖direction a‖ * ‖direction b - direction a‖ := norm_cross_le _ _
      _ = ‖direction a - direction b‖ := by rw [norm_direction ha, one_mul, norm_sub_rev]
      _ ≤ c := hc
  rw [hcross, norm_smul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg a) (norm_nonneg b))]
  nlinarith [mul_le_mul_of_nonneg_left hangle (mul_nonneg (norm_nonneg a) (norm_nonneg b))]

/-- Lipschitz coherence of the direction on the high-vorticity set. There is
no condition on pairs for which either vorticity is at or below `Ω`. -/
def DirectionLipschitzAbove (u : FourierVelocity) (Ω K : ℝ) : Prop :=
  ∀ x y : T3, Ω < ‖LocalLowDiffusionBudget.fullVorticity u x‖ →
    Ω < ‖LocalLowDiffusionBudget.fullVorticity u y‖ →
    ‖direction (LocalLowDiffusionBudget.fullVorticity u x) -
      direction (LocalLowDiffusionBudget.fullVorticity u y)‖ ≤ K * ‖x - y‖

/-- Conversion to the precise angular hypothesis of the certified kernel
estimate; the Lipschitz constant is unchanged. -/
theorem thresholdCoherent_of_directionLipschitzAbove {u : FourierVelocity} {Ω K : ℝ}
    (hΩ : 0 ≤ Ω) (h : DirectionLipschitzAbove u Ω K) : ThresholdCoherent u Ω K := by
  intro x y hx hy
  have hx₀ : LocalLowDiffusionBudget.fullVorticity u x ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_gt (hΩ.trans_lt hx))
  exact norm_cross_le_of_direction_sub_le hx₀ (h x y hx hy)

/-- **Coherence on one horizon gives continuation past that horizon.** The
threshold and direction constant are common to all available prefixes.
The already proved angular estimate pays the eighth moment from energy;
no stochastic deformation estimate is assumed for this theorem. -/
theorem exists_tameSolutionOn_past_horizon_of_directionLipschitzAbove
    {m : ℕ} {nu H : ℝ} {u₀ : FourierVelocity} (hm : 7 ≤ m) (hnu : 0 < nu) (hH : 0 < H)
    (hr : ∀ q, u₀ (-q) = coefficientConjugate (u₀ q))
    (hd : ∀ q, modeDot q (u₀ q) = 0) (hz : u₀ 0 = 0)
    {E₀ : ℝ} (hE₀0 : 0 ≤ E₀) (hE₀ : ∀ F, velocityEnergy m F u₀ ≤ E₀)
    (Ω K : ℝ) (hΩ : 0 < Ω)
    (hcoh : ∀ T, T ≤ H → ∀ c : TameSolutionOn nu m u₀ T,
      ∀ t ∈ Ico (0 : ℝ) T, DirectionLipschitzAbove (c.coefficients t) Ω K) :
    ∃ T, H < T ∧ Nonempty (TameSolutionOn nu m u₀ T) := by
  obtain ⟨C, hC, hb⟩ := exists_stretching_bound_threshold nu hnu
  let K₈ := LocalVorticityEighthMoment.meanEnergy u₀ *
    Real.exp (8 * (C * K ^ 2 * InfiniteConvectionEnergy.kineticEnergy u₀ / (2 * nu ^ 2) +
      C * Ω ^ 2 / nu * H))
  apply exists_tameSolutionOn_past_horizon_of_orderOne_bound hm hnu hH hr hd hz hE₀0 hE₀
    (max 1 K₈ / Real.pi ^ 2) (div_nonneg (le_max_iff.mpr (Or.inl (by norm_num))) (sq_nonneg _))
  intro T hT c τ hτ F
  have hc : ∀ t ∈ Ico (0 : ℝ) T, ThresholdCoherent (c.coefficients t) Ω K :=
    fun t ht ↦ thresholdCoherent_of_directionLipschitzAbove hΩ.le (hcoh T hT c t ht)
  have h := meanEnergy_le_of_thresholdCoherent hm hnu hC hb c Ω K hc τ hτ
  have hτH : τ ≤ H := hτ.2.le.trans hT
  have hcoef : 0 ≤ C * Ω ^ 2 / nu := by positivity
  have hE : LocalVorticityEighthMoment.meanEnergy (c.coefficients τ) ≤ K₈ :=
    h.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hτH hcoef]))
      (LocalVorticityEighthMoment.meanEnergy_nonneg _))
  obtain ⟨B, hB⟩ := c.order_local τ hτ.2
  have hB5 : ∀ Q : Finset Wavevector, velocityEnergy 5 Q (c.coefficients τ) ≤ B :=
    fun Q ↦ (velocityEnergy_le_of_order_le (by omega) _ Q).trans (hB τ ⟨hτ.1, le_rfl⟩ Q)
  exact velocityEnergy_one_le_of_meanEnergy _ (summable_fourierMoment_one _ hB5)
    (c.reality τ) (c.transverse τ) (c.zero τ) hE F

/-- **Periodic Constantin–Fefferman continuation.** Above some positive
threshold the normalized vorticity direction is Lipschitz, with constants
uniform over all prefixes of a prescribed horizon. If this holds on each
finite horizon, the actual periodic solution is global. -/
theorem nonempty_globalSolution_of_directionLipschitzAbove {m : ℕ} {nu : ℝ}
    {u₀ : FourierVelocity} (hm : 7 ≤ m) (hnu : 0 < nu)
    (hr : ∀ q, u₀ (-q) = coefficientConjugate (u₀ q))
    (hd : ∀ q, modeDot q (u₀ q) = 0) (hz : u₀ 0 = 0)
    {E₀ : ℝ} (hE₀0 : 0 ≤ E₀) (hE₀ : ∀ F, velocityEnergy m F u₀ ≤ E₀)
    (hcoh : ∀ H, 0 < H → ∃ Ω K, 0 < Ω ∧
      ∀ T, T ≤ H → ∀ c : TameSolutionOn nu m u₀ T,
        ∀ t ∈ Ico (0 : ℝ) T, DirectionLipschitzAbove (c.coefficients t) Ω K) :
    Nonempty (GlobalSolution nu m u₀) := by
  apply nonempty_globalSolution_of_thresholdCoherent hm hnu hr hd hz hE₀0 hE₀
  intro H hH
  obtain ⟨Ω, K, hΩ, hK⟩ := hcoh H hH
  exact ⟨Ω, K, fun T hT c t ht ↦
    thresholdCoherent_of_directionLipschitzAbove hΩ.le (hK T hT c t ht)⟩

/-- The same explicit direction hypothesis gives the existing official
periodic statement, without an additional physical continuation assumption. -/
theorem periodicStatementB_of_directionLipschitzAbove {m : ℕ} (hm : 7 ≤ m)
    (h : ∀ nu : ℝ, 0 < nu → ∀ u₀ : FourierVelocity, Admissible m u₀ →
      ∀ H, 0 < H → ∃ Ω K, 0 < Ω ∧
        ∀ T, T ≤ H → ∀ c : TameSolutionOn nu m u₀ T,
          ∀ t ∈ Ico (0 : ℝ) T, DirectionLipschitzAbove (c.coefficients t) Ω K) :
    OfficialPeriodicProblem.PeriodicStatementB := by
  apply periodicStatementB_of_thresholdCoherent hm
  intro nu hnu u₀ hu H hH
  obtain ⟨Ω, K, hΩ, hK⟩ := h nu hnu u₀ hu H hH
  exact ⟨Ω, K, fun T hT c t ht ↦
    thresholdCoherent_of_directionLipschitzAbove hΩ.le (hK T hT c t ht)⟩

end Mettapedia.FluidDynamics.NavierStokes.DirectionCoherenceContinuation
