import MettapediaNS.StochasticCauchyContinuation
import Mettapedia.FluidDynamics.NavierStokes.StochasticLagrangian.FourierGlobalSolution

/-!
# Expected stochastic deformation and periodic BKM continuation

The vorticity here is the reconstructed curl of the actual unforced
periodic Fourier solution. The supplied Cauchy identity uses an arbitrary
probability space, not a finite approximation to Brownian motion. One
nonnegative, time-integrable expectation envelope must work uniformly
in space and for every same-datum solution prefix of the stated horizon.
This bounds the spatial vorticity supremum and supplies the existing
periodic BKM consumer. It does not construct the stochastic representation
or prove the arbitrary-data envelope estimate.

The finite-horizon theorem extends past that horizon, rather than merely
showing integrability on each strictly shorter interval separately.
The mean-zero frame is the one used by the existing Fourier continuation
library; no periodic field is treated as an L2 field on the whole space.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.PeriodicStochasticCauchyContinuation

open MeasureTheory Set PeriodicFourierTriad PancakeCurlOutputTail PancakeBlockReality
  PancakeHigherSobolevWeights PancakeHigherSobolevVelocityRate PancakeHigherLocalVelocity
  PancakeLatticeDecayEnvelope PancakeHigherDerivativeMoments PancakeLocalInfiniteVelocity
  LocalLowDiffusionBudget LocalEnstrophyDiffusion FourierTameTriad FourierContinuation
  FourierTameContinuation FourierVorticitySupContinuation FourierEighthMomentControl
  FourierGlobalSolution StochasticCauchyContinuation

local notation "T3" => UnitAddTorus (Fin 3)

/-- The actual spatial supremum is continuous on every shorter closed
interval, using the existing common Fourier envelope. -/
theorem continuousOn_vorticitySup_of_tame {m : ℕ} {nu T : ℝ}
    {u₀ : FourierVelocity} (hm : 7 ≤ m) (c : TameSolutionOn nu m u₀ T)
    {S : ℝ} (_hS : 0 ≤ S) (hST : S < T) :
    ContinuousOn (fun t ↦ vorticitySup (c.coefficients t)) (Icc 0 S) := by
  obtain ⟨B, hB⟩ := c.sobolev_local S hST
  obtain ⟨E, hE⟩ := c.order_local S hST
  let s := restrictLocal c.toSolutionOn hST hB
  let g : Wavevector → ℝ := fun k ↦ Real.sqrt E * latticeDecayWeight k
  have hSum : Summable g := summable_latticeDecayWeight.mul_left _
  have h6 : ∀ t ∈ Icc (0 : ℝ) S, ∀ F : Finset Wavevector,
      velocityEnergy (2 + 4) F (s.coefficients t) ≤ E :=
    fun t ht F ↦ (velocityEnergy_le_of_order_le (by omega) _ F).trans (hE t ht F)
  exact continuousOn_vorticitySup s g hSum
    (fun t ht k ↦ orderMoment_le_latticeEnvelope 2 _ E (h6 t ht) k)

/-- Pointwise Cauchy reconstruction gives the spatial supremum before any
time integral is taken; expectation and supremum are never interchanged. -/
theorem vorticitySup_le_of_expectedCauchyBound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (u₀ u : FourierVelocity) (M g : ℝ) (hM : 0 ≤ M)
    (h₀ : ∀ x : T3, ‖fullVorticity u₀ x‖ ≤ M)
    (hrep : ∀ x, ExpectedCauchyBound μ (fullVorticity u₀) (fullVorticity u x) g) :
    vorticitySup u ≤ M * g := by
  exact ciSup_le fun x ↦ norm_le_of_expectedCauchyBound (hrep x) hM h₀

/-- A common integrable expected-deformation envelope gives a uniform BKM
integral for every endpoint of the actual periodic prefix. -/
theorem vorticitySup_integral_le_of_expectedCauchyBound {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) {m : ℕ} {nu T H : ℝ}
    {u₀ : FourierVelocity} (hm : 7 ≤ m) (c : TameSolutionOn nu m u₀ T)
    (M : ℝ) (hM : 0 ≤ M) (h₀ : ∀ x : T3, ‖fullVorticity u₀ x‖ ≤ M)
    (g : ℝ → ℝ) (hTH : T ≤ H) (hg₀ : ∀ t, 0 ≤ g t)
    (hg : IntervalIntegrable g volume 0 H)
    (hrep : ∀ t ∈ Ico (0 : ℝ) T, ∀ x,
      ExpectedCauchyBound μ (fullVorticity u₀) (fullVorticity (c.coefficients t) x) (g t))
    (τ : ℝ) (hτ : τ ∈ Ico (0 : ℝ) T) :
    (∫ t in (0 : ℝ)..τ, vorticitySup (c.coefficients t)) ≤
      M * ∫ t in (0 : ℝ)..H, g t := by
  have hτH : τ ≤ H := hτ.2.le.trans hTH
  have hH : 0 ≤ H := hτ.1.trans hτH
  have hsub : uIcc (0 : ℝ) τ ⊆ uIcc (0 : ℝ) H := by
    rw [uIcc_of_le hτ.1, uIcc_of_le hH]
    exact Icc_subset_Icc le_rfl hτH
  have hgt := hg.mono_set hsub
  calc
    (∫ t in (0 : ℝ)..τ, vorticitySup (c.coefficients t))
        ≤ ∫ t in (0 : ℝ)..τ, M * g t := by
      apply intervalIntegral.integral_mono_on hτ.1
        ((continuousOn_vorticitySup_of_tame hm c hτ.1 hτ.2).intervalIntegrable_of_Icc hτ.1)
        (hgt.const_mul _)
      intro t ht
      exact vorticitySup_le_of_expectedCauchyBound μ u₀ _ M _ hM h₀
        (hrep t ⟨ht.1, ht.2.trans_lt hτ.2⟩)
    _ = M * ∫ t in (0 : ℝ)..τ, g t := intervalIntegral.integral_const_mul _ _
    _ ≤ M * ∫ t in (0 : ℝ)..H, g t :=
      mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_interval le_rfl hτ.1 hτH
          (Filter.Eventually.of_forall hg₀) hg) hM

/-- A finite BKM budget on one horizon gives a common order-one bound,
using the already certified enstrophy growth and Parseval estimates. -/
theorem orderOne_le_of_vorticitySup_integral_bound {m : ℕ} {nu T : ℝ}
    {u₀ : FourierVelocity} (hm : 7 ≤ m) (hnu : 0 ≤ nu)
    (c : TameSolutionOn nu m u₀ T) (G : ℝ)
    (hG : ∀ τ ∈ Ico (0 : ℝ) T,
      (∫ t in (0 : ℝ)..τ, vorticitySup (c.coefficients t)) ≤ G)
    (τ : ℝ) (hτ : τ ∈ Ico (0 : ℝ) T) (F : Finset Wavevector) :
    velocityEnergy 1 F (c.coefficients τ) ≤
      meanEnstrophy u₀ * Real.exp (90 * G) / Real.pi ^ 2 := by
  obtain ⟨B, hB⟩ := c.order_local τ hτ.2
  have hB5 : ∀ Q : Finset Wavevector, velocityEnergy 5 Q (c.coefficients τ) ≤ B :=
    fun Q ↦ (velocityEnergy_le_of_order_le (by omega) _ Q).trans (hB τ ⟨hτ.1, le_rfl⟩ Q)
  have hZ := meanEnstrophy_le_of_tame m hm hnu c τ hτ
  have he : Real.exp (90 * ∫ t in (0 : ℝ)..τ, vorticitySup (c.coefficients t)) ≤
      Real.exp (90 * G) := Real.exp_le_exp.mpr (by linarith [hG τ hτ])
  have hZ' := hZ.trans (mul_le_mul_of_nonneg_left he (meanEnstrophy_nonneg _))
  exact (velocityEnergy_one_le _ (summable_fourierMoment_one _ hB5)
    (c.reality τ) (c.transverse τ) (c.zero τ) F).trans
      (div_le_div_of_nonneg_right hZ' (by positivity))

/-- The existing order-one continuation theorem localized to one horizon,
including extension past its endpoint. -/
theorem exists_tameSolutionOn_past_horizon_of_orderOne_bound {m : ℕ} {nu H : ℝ}
    {u₀ : FourierVelocity} (hm : 7 ≤ m) (hnu : 0 < nu) (hH : 0 < H)
    (hr : ∀ q, u₀ (-q) = coefficientConjugate (u₀ q))
    (hd : ∀ q, modeDot q (u₀ q) = 0) (hz : u₀ 0 = 0)
    {E₀ : ℝ} (hE₀0 : 0 ≤ E₀) (hE₀ : ∀ F, velocityEnergy m F u₀ ≤ E₀)
    (K : ℝ) (hK₀ : 0 ≤ K)
    (hK : ∀ T, T ≤ H → ∀ c : TameSolutionOn nu m u₀ T,
      ∀ τ ∈ Ico (0 : ℝ) T, ∀ F, velocityEnergy 1 F (c.coefficients τ) ≤ K) :
    ∃ T, H < T ∧ Nonempty (TameSolutionOn nu m u₀ T) := by
  obtain ⟨c⟩ := exists_tameSolutionOn_of_orderOne_at m (by omega) hnu u₀ hr hd hz hE₀0 hE₀ hH hK
  let M := 2 * (E₀ + tameRateConst m nu * K ^ (4 * m + 1) * H)
  have hM₀ : 0 ≤ M := by
    dsimp [M]
    exact mul_nonneg (by norm_num) (add_nonneg hE₀0
      (mul_nonneg (mul_nonneg (tameRateConst_nonneg m hnu) (pow_nonneg hK₀ _)) hH.le))
  refine ⟨H + window m nu M / 2, ?_, ?_⟩
  · linarith [window_pos m hnu hM₀]
  · exact c.extend_of_orderOne m (by omega) hnu hH (hK H le_rfl c) hE₀ le_rfl

/-- A common finite BKM budget on `[0,H)` extends the actual periodic
solution past `H`. Finiteness on each prefix separately is insufficient. -/
theorem exists_tameSolutionOn_past_horizon_of_vorticitySup_bound {m : ℕ} {nu H : ℝ}
    {u₀ : FourierVelocity} (hm : 7 ≤ m) (hnu : 0 < nu) (hH : 0 < H)
    (hr : ∀ q, u₀ (-q) = coefficientConjugate (u₀ q))
    (hd : ∀ q, modeDot q (u₀ q) = 0) (hz : u₀ 0 = 0)
    {E₀ : ℝ} (hE₀0 : 0 ≤ E₀) (hE₀ : ∀ F, velocityEnergy m F u₀ ≤ E₀) (G : ℝ)
    (hG : ∀ T, T ≤ H → ∀ c : TameSolutionOn nu m u₀ T,
      ∀ τ ∈ Ico (0 : ℝ) T,
        (∫ t in (0 : ℝ)..τ, vorticitySup (c.coefficients t)) ≤ G) :
    ∃ T, H < T ∧ Nonempty (TameSolutionOn nu m u₀ T) := by
  have hK₀ : 0 ≤ meanEnstrophy u₀ * Real.exp (90 * G) / Real.pi ^ 2 :=
    div_nonneg (mul_nonneg (meanEnstrophy_nonneg _) (Real.exp_pos _).le) (sq_nonneg _)
  apply exists_tameSolutionOn_past_horizon_of_orderOne_bound hm hnu hH hr hd hz hE₀0 hE₀
    (meanEnstrophy u₀ * Real.exp (90 * G) / Real.pi ^ 2) hK₀
  intro T hT c τ hτ F
  exact orderOne_le_of_vorticitySup_integral_bound hm hnu.le c G (hG T hT c) τ hτ F

/-- **Stochastic Cauchy plus BKM on T3.** A supplied original-data envelope
for the expected deformation of every prefix gives regularity past `H`. -/
theorem exists_tameSolutionOn_past_horizon_of_expectedCauchyBound {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) {m : ℕ} {nu H : ℝ} {u₀ : FourierVelocity}
    (hm : 7 ≤ m) (hnu : 0 < nu) (hH : 0 < H)
    (hr : ∀ q, u₀ (-q) = coefficientConjugate (u₀ q))
    (hd : ∀ q, modeDot q (u₀ q) = 0) (hz : u₀ 0 = 0)
    {E₀ : ℝ} (hE₀0 : 0 ≤ E₀) (hE₀ : ∀ F, velocityEnergy m F u₀ ≤ E₀)
    (M : ℝ) (hM : 0 ≤ M) (h₀ : ∀ x : T3, ‖fullVorticity u₀ x‖ ≤ M)
    (g : ℝ → ℝ) (hg₀ : ∀ t, 0 ≤ g t) (hg : IntervalIntegrable g volume 0 H)
    (hrep : ∀ T, T ≤ H → ∀ c : TameSolutionOn nu m u₀ T,
      ∀ t ∈ Ico (0 : ℝ) T, ∀ x,
        ExpectedCauchyBound μ (fullVorticity u₀) (fullVorticity (c.coefficients t) x) (g t)) :
    ∃ T, H < T ∧ Nonempty (TameSolutionOn nu m u₀ T) := by
  apply exists_tameSolutionOn_past_horizon_of_vorticitySup_bound hm hnu hH hr hd hz hE₀0 hE₀
    (M * ∫ t in (0 : ℝ)..H, g t)
  intro T hT c τ hτ
  exact vorticitySup_integral_le_of_expectedCauchyBound μ hm c M hM h₀ g hT hg₀ hg
    (hrep T hT c) τ hτ

/-- The same original-data expectation contract on every finite horizon
gives the existing global periodic solution. -/
theorem nonempty_globalSolution_of_expectedCauchyBound {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) {m : ℕ} {nu : ℝ} {u₀ : FourierVelocity}
    (hm : 7 ≤ m) (hnu : 0 < nu)
    (hr : ∀ q, u₀ (-q) = coefficientConjugate (u₀ q))
    (hd : ∀ q, modeDot q (u₀ q) = 0) (hz : u₀ 0 = 0)
    {E₀ : ℝ} (hE₀0 : 0 ≤ E₀) (hE₀ : ∀ F, velocityEnergy m F u₀ ≤ E₀)
    (M : ℝ) (hM : 0 ≤ M) (h₀ : ∀ x : T3, ‖fullVorticity u₀ x‖ ≤ M)
    (hgate : ∀ H, 0 < H → ∃ g : ℝ → ℝ, (∀ t, 0 ≤ g t) ∧
      IntervalIntegrable g volume 0 H ∧
      ∀ T, T ≤ H → ∀ c : TameSolutionOn nu m u₀ T,
        ∀ t ∈ Ico (0 : ℝ) T, ∀ x,
          ExpectedCauchyBound μ (fullVorticity u₀) (fullVorticity (c.coefficients t) x) (g t)) :
    Nonempty (GlobalSolution nu m u₀) := by
  apply nonempty_globalSolution_of_vorticitySup hm hnu hr hd hz hE₀0 hE₀
  intro H hH
  obtain ⟨g, hg₀, hg, hrep⟩ := hgate H hH
  exact ⟨M * ∫ t in (0 : ℝ)..H, g t,
    fun T hT c τ hτ ↦ vorticitySup_integral_le_of_expectedCauchyBound μ hm c M hM h₀ g
      hT hg₀ hg (hrep T hT c) τ hτ⟩

end Mettapedia.FluidDynamics.NavierStokes.PeriodicStochasticCauchyContinuation
