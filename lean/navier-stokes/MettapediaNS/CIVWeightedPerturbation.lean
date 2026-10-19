import MettapediaNS.CIVQuadraticPerturbation

/-!
# The exact weighted angular-defect input to stretching absorption

The original almost-everywhere bound is upgraded only by the existing
local continuity theorem. Both velocity and actual operator-derivative
bounds come from the same weighted sum; no asymmetry norm is replaced.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVWeightedPerturbation

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement (VelocityField SpaceTime spatialDivergence)
open SwirlBudget AveragedSwirl CIVAngularMean CIVAngularEquation CIVAngularLocal
open CIVLocalQuadraticBound CIVQuadraticPerturbation
open EulerSmoothLimit
open scoped Topology ContDiff

private theorem scalar_weighted_bounds {s ε A B : ℝ} (hs : 0 < s)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (he : Real.sqrt s * A + s * B ≤ ε) :
    A ≤ ε / Real.sqrt s ∧ B ≤ ε / s := by
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  constructor
  · rw [le_div_iff₀ hr]
    nlinarith [mul_nonneg hs.le hB]
  · rw [le_div_iff₀ hs]
    nlinarith [mul_nonneg hr.le hA]

/-- Both actual bounds follow from the exact weighted sum at the original
negative physical time. The derivative retains its operator norm. -/
theorem fluctuation_bounds_of_ae {u : VelocityField} {a b r t ε : ℝ} {x : Space}
    (hu : ContDiffOn ℝ 1 u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (ht0 : t < 0) (hx : x ∈ ball (0 : Space) r)
    (hE : ∀ᵐ z ∂volume.restrict (CIVLocalCutoff.cylinder a b r), weightedDefect u z ≤ ε) :
    let U := fun y => u (t, y)
    let W := fun y => U y - meanVel U y
    ‖W x‖ ≤ ε / Real.sqrt (-t) ∧ ‖fderiv ℝ W x‖ ≤ ε / (-t) := by
  have hs : 0 < -t := neg_pos.mpr ht0
  have he : weightedDefect u (t, x) ≤ ε := weightedDefect_le_of_ae hu hE ⟨ht, hx⟩
  let U := fun y => u (t, y)
  let W := fun y => U y - meanVel U y
  change Real.sqrt (-t) * ‖W x‖ + (-t) * ‖fderiv ℝ W x‖ ≤ ε at he
  change ‖W x‖ ≤ _ ∧ ‖fderiv ℝ W x‖ ≤ _
  exact scalar_weighted_bounds hs (norm_nonneg _) (norm_nonneg _) he

/-- The exact original AE weighted input pays the full local stretching
perturbation with a cutoff-independent temporal coefficient. -/
theorem stretching_perturbation_of_ae {u : VelocityField} {a b r t R ε α : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (ht0 : t < 0) (hR : 0 < R) (hRr : R < r)
    (hdiv : ∀ x ∈ ball (0 : Space) r, spatialDivergence u t x = 0)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχrot : ∀ θ y, χ (rot θ y) = χ y)
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R) (hε : 0 ≤ ε) (hα : 0 < α)
    (hE : ∀ᵐ z ∂volume.restrict (CIVLocalCutoff.cylinder a b r), weightedDefect u z ≤ ε) :
    let U := fun y => u (t, y)
    let V := meanVel U
    let W := fun y => U y - V y
    |quadraticStretching χ U U - quadraticStretching χ V V| ≤
      α * vorticityGradientEnergy χ U +
        ((ε + (450 / α) * ε ^ 2) / (-t)) * vorticityEnergy χ U +
        (720 / α) * (ε ^ 2 / (-t)) * cutoffVelocityEnergy χ V +
        (8 * α / 5) * cutoffDerivativeEnergy χ V + 2 * |boundaryWork χ V W| := by
  have hs : 0 < -t := neg_pos.mpr ht0
  have hr : 0 < Real.sqrt (-t) := Real.sqrt_pos.mpr hs
  have hb (x : Space) (hx : x ∈ tsupport χ) :=
    fluctuation_bounds_of_ae (hu.of_le (by simp)) ht ht0
      (show x ∈ ball (0 : Space) r from
        mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp (hsχ hx)).trans_lt hRr)) hE
  have hh := full_stretching_perturbation_on_cylinder hu ht hR hRr hdiv hχ hχrot hsχ
    (div_nonneg hε hr.le) (div_nonneg hε hs.le) hα
    (fun x hx => (hb x hx).1) (fun x hx => (hb x hx).2)
  have hm : (ε / Real.sqrt (-t)) ^ 2 = ε ^ 2 / (-t) := by
    rw [div_pow, Real.sq_sqrt hs.le]
  have hc : ε / (-t) + (450 / α) * (ε ^ 2 / (-t)) =
      (ε + (450 / α) * ε ^ 2) / (-t) := by ring
  simpa only [hm, hc] using hh

/-- A positive threshold determined solely by the desired bulk price and
diffusion allocation. No cutoff or annular quantity enters its choice. -/
theorem exists_bulk_threshold {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ η → ε + (450 / α) * ε ^ 2 ≤ δ := by
  let c := 450 / α
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hden : 0 < 1 + c := by positivity
  refine ⟨min 1 (δ / (1 + c)), lt_min (by norm_num) (div_pos hδ hden), ?_⟩
  intro ε hε he
  have hε1 : ε ≤ 1 := he.trans (min_le_left _ _)
  have hεd : ε * (1 + c) ≤ δ := (le_div_iff₀ hden).mp (he.trans (min_le_right _ _))
  have hsq : ε ^ 2 ≤ ε := by nlinarith
  have hh := mul_le_mul_of_nonneg_left hsq hc
  change ε + c * ε ^ 2 ≤ δ
  nlinarith

end Mettapedia.FluidDynamics.NavierStokes.CIVWeightedPerturbation
