import MettapediaNS.CIVEnstrophyFluxPayment

/-!
# The full fluid's localized enstrophy differential estimate

The complete time estimate is derived from the original unforced fluid,
its exact weighted angular defect, its meridional observation and one
physical annular C1 bound. The same cutoff allowance pays all boundary
terms. Neither a scalar energy budget nor an independently controlled
mean force is added as a hypothesis.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVEnstrophyTimePayment

open Set Filter Function MeasureTheory Metric InnerProductSpace
open _root_.NavierStokes.ProblemStatement
  (VelocityField PressureField navierStokesResidual spatialDivergence)
open SwirlBudget CIVAngularEquation CIVAngularSmooth CIVAngularCurl CIVAngularTensor
open CIVLocalQuadraticBound CIVFullStretchingPayment CIVEnstrophyBalance
open CIVAnnularCutoffCosts CIVAnnularPerturbation CIVEnstrophyFluxPayment
open CIVWeightedPerturbation CIVRecedingPhysicalObservers CIVCartesianSwirl CIVQuadraticAbsorption
open EulerSmoothLimit
open scoped Topology ContDiff

/-- Actual local enstrophy retains one full unit of dissipation after
paying stretching, diffusion flux and transport flux. The universal
principal constants are separate from the literal cutoff allowance. -/
theorem original_differential_bound {u : VelocityField} {p : PressureField}
    {a₀ a r ρ R η ε K : ℝ}
    (ha : a₀ < a) (ha0 : a < 0) (hR : 0 < R) (hRr : R < r) (hρR : ρ ≤ R)
    (hη : 0 ≤ η) (hηquarter : η ≤ 1 / 4) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a₀ 0 r))
    (hp : ∀ t ∈ Ioo a₀ 0,
      ContDiffOn ℝ 1 (fun y : Space => p (t, y)) (ball (0 : Space) r))
    (heq : ∀ t ∈ Ioo a₀ 0, ∀ y ∈ ball (0 : Space) r, navierStokesResidual u p t y = 0)
    (hdiv : ∀ t ∈ Ioo a₀ 0, ∀ y ∈ ball (0 : Space) r, spatialDivergence u t y = 0)
    (hE : ∀ᵐ z ∂volume.restrict (CIVLocalCutoff.cylinder a₀ 0 r), weightedDefect u z ≤ ε)
    (hsize : ∀ t ∈ Ico a 0, ∀ x ∈ closedBall (0 : Space) R,
      (-t) * physicalMeridionalSize (meanVelocity u)
        (t, (Real.sqrt (x 0 ^ 2 + x 1 ^ 2), x 2)) ≤ η)
    (hsource : ∀ t ∈ Ico a 0, ∀ x ∈ closedBall (0 : Space) R \ ball (0 : Space) ρ,
      ‖u (t, x)‖ ≤ K ∧ ‖fderiv ℝ (fun y => u (t, y)) x‖ ≤ K)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχrot : ∀ θ y, χ (rot θ y) = χ y)
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R)
    (hsgrad : tsupport (gradient χ) ⊆ closedBall (0 : Space) R \ ball (0 : Space) ρ) :
    let C₀ := principalConstant (1 / 8)
    let A := annularAllowance χ K
    let Y := fun t => vorticityEnergy χ (fun y => u (t, y))
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico a 0,
      HasDerivAt Y (deriv Y t) t ∧
      deriv Y t + vorticityGradientEnergy χ (fun y => u (t, y)) ≤
        (2 * C₀ * (η + ε + ε ^ 2 + 32 * ε ^ 4) / (-t) +
          4 * C₀ * C ^ 2 * (-t) ^ (-2 * η)) * (Y t + A) + (4 * C₀ + 48) * A := by
  obtain ⟨C, hC, hg⟩ := original_stretching_all_prefixes ha ha0 hR hRr hρR hη hηquarter
    hε hK (show (0 : ℝ) < 1 / 4 by norm_num) hu hp heq hdiv hE hsize hsource
      hχ hχrot hsχ hsgrad
  refine ⟨C, hC, ?_⟩
  intro t ht
  have ht' : t ∈ Ioo a₀ 0 := ⟨ha.trans_le ht.1, ht.2⟩
  have hder := original_enstrophy_hasDerivAt hu (hp t ht') ht' hR hRr
    (heq t ht') (hdiv t ht') hχ hsχ
  have hflux := original_flux_bounds hu ht' hR hRr hK (show (0 : ℝ) < 1 / 2 by norm_num)
    (hsource t ht) hχ hsχ hsgrad
  have hS := squareCost_nonneg χ
  have hL := productCost_nonneg χ
  have hKS : 0 ≤ K ^ 2 * squareCost χ := mul_nonneg (sq_nonneg K) hS
  have hKL : 0 ≤ K ^ 3 * productCost χ := mul_nonneg (pow_nonneg hK _) hL
  have hA : 48 * K ^ 2 * squareCost χ + 12 * K ^ 3 * productCost χ ≤
      48 * annularAllowance χ K := by
    unfold annularAllowance
    nlinarith
  have hcut : -2 * diffusionWork χ (fun y => u (t, y)) +
      transportWork χ (fun y => u (t, y)) ≤
        (1 / 2) * vorticityGradientEnergy χ (fun y => u (t, y)) +
          48 * annularAllowance χ K := by
    dsimp only at hflux
    norm_num at hflux
    linarith [neg_le_abs (diffusionWork χ (fun y => u (t, y))),
      le_abs_self (transportWork χ (fun y => u (t, y)))]
  refine ⟨hder.differentiableAt.hasDerivAt, ?_⟩
  dsimp only
  rw [hder.deriv]
  have hg' := hg t ht
  dsimp only at hg'
  norm_num only at hg'
  ring_nf at hg' ⊢
  linarith only [hg', hcut]

end Mettapedia.FluidDynamics.NavierStokes.CIVEnstrophyTimePayment
