import MettapediaNS.CIVAnnularCutoffCosts

/-!
# A uniform annular allowance for the actual angular perturbation

The principal constant depends only on the diffusion allocation. The
allowance is constructed explicitly from the cutoff and the supplied
original-fluid annular bound. Its formula contains no observation time.
The theorem does not assert existence of that uniform terminal bound.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVAnnularPerturbation

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement (VelocityField SpaceTime spatialDivergence)
open SwirlBudget AveragedSwirl CIVAngularEquation
open CIVLocalQuadraticBound CIVQuadraticPerturbation CIVWeightedPerturbation CIVAnnularCutoffCosts
open EulerSmoothLimit
open scoped Topology ContDiff

def principalConstant (α : ℝ) : ℝ := 49 + 720 / α + 24 * α / 5

def annularAllowance (χ : Space → ℝ) (K : ℝ) : ℝ :=
  1 + K ^ 2 * squareCost χ + K ^ 3 * productCost χ

theorem annularAllowance_ge_one (χ : Space → ℝ) {K : ℝ} (hK : 0 ≤ K) :
    1 ≤ annularAllowance χ K := by
  have h0 := mul_nonneg (sq_nonneg K) (squareCost_nonneg χ)
  have h1 := mul_nonneg (pow_nonneg hK 3) (productCost_nonneg χ)
  dsimp [annularAllowance]
  linarith

private theorem constant_bounds {α : ℝ} (hα : 0 < α) :
    1 ≤ principalConstant α ∧ 450 / α ≤ principalConstant α ∧
    720 / α ≤ principalConstant α ∧ 24 * α / 5 ≤ principalConstant α ∧
    48 ≤ principalConstant α := by
  have h0 : 0 ≤ 720 / α := by positivity
  have h1 : 0 ≤ 24 * α / 5 := by positivity
  have h2 : (450 : ℝ) / α ≤ 720 / α := div_le_div_of_nonneg_right (by norm_num) hα.le
  dsimp [principalConstant]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- A common scalar allowance absorbs the explicitly priced annular
terms for both the mean and angular-complement estimates. -/
theorem scalar_bundle {T M Y X Z m d α : ℝ}
    (hY : 0 ≤ Y) (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hd : 0 ≤ d) (hα : 0 < α)
    (h : T ≤ α * M + (d + (450 / α) * m ^ 2) * Y +
      (720 / α) * m ^ 2 * X + (24 * α / 5) * X + 48 * Z) :
    T ≤ α * M + principalConstant α * (d + m ^ 2) * (Y + (1 + X + Z)) +
      principalConstant α * (1 + X + Z) := by
  let C := principalConstant α
  let A := 1 + X + Z
  have hc := constant_bounds hα
  have hC : 0 ≤ C := (show (0 : ℝ) ≤ 1 by norm_num).trans hc.1
  have hA : 0 ≤ A := by dsimp [A]; linarith
  have hXA : X ≤ A := by dsimp [A]; linarith
  have hXZA : X + Z ≤ A := by dsimp [A]; linarith
  have hcoef : d + (450 / α) * m ^ 2 ≤ C * (d + m ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hc.1 hd,
      mul_le_mul_of_nonneg_right hc.2.1 (sq_nonneg m)]
  have hbulk := mul_le_mul_of_nonneg_right hcoef hY
  have h0 : (720 / α) * m ^ 2 * X ≤ C * m ^ 2 * A := by
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc.2.2.1 (sq_nonneg m)) hX).trans
      (mul_le_mul_of_nonneg_left hXA (mul_nonneg hC (sq_nonneg m)))
  have h1 : (24 * α / 5) * X + 48 * Z ≤ C * A := by
    have hx := mul_le_mul_of_nonneg_right hc.2.2.2.1 hX
    have hz := mul_le_mul_of_nonneg_right hc.2.2.2.2 hZ
    have ha := mul_le_mul_of_nonneg_left hXZA hC
    nlinarith
  change T ≤ α * M + C * (d + m ^ 2) * (Y + A) + C * A
  nlinarith [mul_nonneg (mul_nonneg hC hd) hA]

/-- Constructive payment of all displayed cutoff costs. A single bound
on the original full fluid supplies the mean and fluctuation prices. -/
theorem stretching_perturbation_with_annular_allowance
    {u : VelocityField} {a b r t ρ R K m d α : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r)
    (hdiv : ∀ x ∈ ball (0 : Space) r, spatialDivergence u t x = 0)
    (hK : 0 ≤ K)
    (hsource : ∀ x ∈ closedBall (0 : Space) R \ ball (0 : Space) ρ,
      ‖u (t, x)‖ ≤ K ∧ ‖fderiv ℝ (fun y => u (t, y)) x‖ ≤ K)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχrot : ∀ θ y, χ (rot θ y) = χ y)
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R)
    (hsgrad : tsupport (gradient χ) ⊆ closedBall (0 : Space) R \ ball (0 : Space) ρ)
    (hm : 0 ≤ m) (hd : 0 ≤ d) (hα : 0 < α)
    (hwm : ∀ x ∈ tsupport χ, ‖u (t, x) - meanVel (fun y => u (t, y)) x‖ ≤ m)
    (hwd : ∀ x ∈ tsupport χ,
      ‖fderiv ℝ (fun y => u (t, y) - meanVel (fun z => u (t, z)) y) x‖ ≤ d) :
    let U := fun y => u (t, y)
    let V := meanVel U
    |quadraticStretching χ U U - quadraticStretching χ V V| ≤
      α * vorticityGradientEnergy χ U +
        principalConstant α * (d + m ^ 2) * (vorticityEnergy χ U + annularAllowance χ K) +
        principalConstant α * annularAllowance χ K := by
  let U := fun y => u (t, y)
  let V := meanVel U
  let W := fun y => U y - V y
  have hb := full_stretching_perturbation_on_cylinder hu ht hR hRr hdiv hχ hχrot hsχ hm hd hα hwm hwd
  have hp := original_cutoff_cost_bounds (hu.of_le (by simp)) ht hR hRr hK hsource hχ hsχ hsgrad
  have h0 := mul_le_mul_of_nonneg_left hp.1 (show 0 ≤ (720 / α) * m ^ 2 by positivity)
  have h1 := mul_le_mul_of_nonneg_left hp.2.1 (show 0 ≤ 8 * α / 5 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hp.2.2 (show (0 : ℝ) ≤ 2 by norm_num)
  have hraw : |quadraticStretching χ U U - quadraticStretching χ V V| ≤
      α * vorticityGradientEnergy χ U + (d + (450 / α) * m ^ 2) * vorticityEnergy χ U +
      (720 / α) * m ^ 2 * (K ^ 2 * squareCost χ) +
      (24 * α / 5) * (K ^ 2 * squareCost χ) + 48 * (K ^ 3 * productCost χ) := by
    dsimp only at hb hp h0 h1 h2
    nlinarith
  have hh := scalar_bundle (hY := show 0 ≤ vorticityEnergy χ U from
      integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    (mul_nonneg (sq_nonneg K) (squareCost_nonneg χ))
    (mul_nonneg (pow_nonneg hK 3) (productCost_nonneg χ)) hd hα hraw
  simpa only [annularAllowance] using hh

/-- The exact AE weighted C1 input enters the same constructed allowance.
The coefficient and its smallness threshold remain cutoff independent. -/
theorem stretching_perturbation_of_ae_with_annular_allowance
    {u : VelocityField} {a b r t ρ R K ε α : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (ht0 : t < 0) (hR : 0 < R) (hRr : R < r)
    (hdiv : ∀ x ∈ ball (0 : Space) r, spatialDivergence u t x = 0)
    (hK : 0 ≤ K)
    (hsource : ∀ x ∈ closedBall (0 : Space) R \ ball (0 : Space) ρ,
      ‖u (t, x)‖ ≤ K ∧ ‖fderiv ℝ (fun y => u (t, y)) x‖ ≤ K)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχrot : ∀ θ y, χ (rot θ y) = χ y)
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R)
    (hsgrad : tsupport (gradient χ) ⊆ closedBall (0 : Space) R \ ball (0 : Space) ρ)
    (hε : 0 ≤ ε) (hα : 0 < α)
    (hE : ∀ᵐ z ∂volume.restrict (CIVLocalCutoff.cylinder a b r), weightedDefect u z ≤ ε) :
    let U := fun y => u (t, y)
    let V := meanVel U
    |quadraticStretching χ U U - quadraticStretching χ V V| ≤
      α * vorticityGradientEnergy χ U +
        principalConstant α * ((ε + ε ^ 2) / (-t)) *
          (vorticityEnergy χ U + annularAllowance χ K) +
        principalConstant α * annularAllowance χ K := by
  have hs : 0 < -t := neg_pos.mpr ht0
  have hr : 0 < Real.sqrt (-t) := Real.sqrt_pos.mpr hs
  have hpoint (x : Space) (hx : x ∈ tsupport χ) :=
    fluctuation_bounds_of_ae (hu.of_le (by simp)) ht ht0
      (show x ∈ ball (0 : Space) r from
        mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp (hsχ hx)).trans_lt hRr)) hE
  have hh := stretching_perturbation_with_annular_allowance hu ht hR hRr hdiv hK hsource
    hχ hχrot hsχ hsgrad (div_nonneg hε hr.le) (div_nonneg hε hs.le) hα
    (fun x hx => (hpoint x hx).1) (fun x hx => (hpoint x hx).2)
  have he : ε / (-t) + (ε / Real.sqrt (-t)) ^ 2 = (ε + ε ^ 2) / (-t) := by
    rw [div_pow, Real.sq_sqrt hs.le]
    ring
  simpa only [he] using hh

/-- One explicit positive threshold works for every cutoff and annulus. -/
theorem exists_universal_weighted_threshold {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ η → principalConstant α * (ε + ε ^ 2) ≤ δ := by
  have hC : 0 < principalConstant α := lt_of_lt_of_le (by norm_num) (constant_bounds hα).1
  have hden : 0 < 2 * principalConstant α := by positivity
  refine ⟨min 1 (δ / (2 * principalConstant α)), lt_min (by norm_num) (div_pos hδ hden), ?_⟩
  intro ε hε he
  have hε1 : ε ≤ 1 := he.trans (min_le_left _ _)
  have hεd := (le_div_iff₀ hden).mp (he.trans (min_le_right _ _))
  have hsq : ε ^ 2 ≤ ε := by nlinarith
  have hh := mul_le_mul_of_nonneg_left hsq hC.le
  nlinarith

end Mettapedia.FluidDynamics.NavierStokes.CIVAnnularPerturbation
