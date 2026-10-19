import MettapediaNS.CIVLocalMixedStretching
import MettapediaNS.CIVAnnularCutoffCosts

/-!
# The original fluid pays the mixed cutoff work

A single full-fluid annular C1 bound pays the actual angular mean's
mixed boundary term. The resulting spatial estimate retains every
cutoff cost. It does not select a uniform terminal regular annulus.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVMixedAnnularPayment

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
  (VelocityField SpaceTime coordinateVector spatialDivergence)
open SwirlBudget AveragedSwirl CIVAngularCurl CIVAngularTensor CIVAxialCurl CIVMeridionalReflection
open CIVLocalQuadraticBound CIVLocalMixedStretching CIVMixedStretchingIBP
open CIVAnnularFieldBounds CIVAnnularCutoffCosts
open EulerSmoothLimit EulerVectorCalculus EulerMeanSolenoidal
open scoped Topology ContDiff InnerProductSpace

private theorem abs_component_le (v : Space) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).1
  rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)

private theorem entry_le {V : Space → Space} {x : Space} {K : ℝ}
    (hD : ‖fderiv ℝ V x‖ ≤ K) (i j : Fin 3) : |(fderiv ℝ V x (e i)) j| ≤ K := by
  have hh : ‖fderiv ℝ V x (e i)‖ ≤ ‖fderiv ℝ V x‖ := by
    simpa only [e, coordinateVector, PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one]
      using (fderiv ℝ V x).le_opNorm (e i)
  exact (abs_component_le _ j).trans (hh.trans hD)

private theorem point_bound {χ : Space → ℝ} {V : Space → Space} {x : Space} {K : ℝ}
    (hK : 0 ≤ K) (hV : ‖V x‖ ≤ K) (hD : ‖fderiv ℝ V x‖ ≤ K)
    (hSq : derivativeSq V x ≤ 3 * K ^ 2) :
    ‖χ x * partialDerivative χ 2 x * (curlField V x) 2 * ⟪V x, axialCurl V x⟫_ℝ‖ ≤
      (4 * K ^ 3) * (|χ x| * ‖gradient χ x‖) := by
  have hΩ : |(curlField V x) 2| ≤ 2 * K := by
    rw [← curlLinear_fderiv]
    change |(fderiv ℝ V x (e 0)) 1 - (fderiv ℝ V x (e 1)) 0| ≤ _
    exact (abs_sub _ _).trans (by linarith [entry_le hD 0 1, entry_le hD 1 0])
  have hH : ‖axialCurl V x‖ ≤ 2 * K := by
    have hh := (norm_axialCurl_sq_le V x).trans hSq
    nlinarith [norm_nonneg (axialCurl V x)]
  have hχ2 : |partialDerivative χ 2 x| ≤ ‖gradient χ x‖ := by
    simpa only [EulerMeanHarmonic.gradient_coordinate] using abs_component_le (gradient χ x) 2
  have hi := (abs_real_inner_le_norm (V x) (axialCurl V x)).trans
    (mul_le_mul hV hH (norm_nonneg _) hK)
  have h0 := mul_le_mul hχ2 hΩ (abs_nonneg _) (norm_nonneg _)
  have h1 := mul_le_mul h0 hi (abs_nonneg _) (by positivity : 0 ≤ ‖gradient χ x‖ * (2 * K))
  have hh := mul_le_mul_of_nonneg_left h1 (abs_nonneg (χ x))
  calc
    _ = |χ x| * ((|partialDerivative χ 2 x| * |(curlField V x) 2|) *
        |⟪V x, axialCurl V x⟫_ℝ|) := by rw [Real.norm_eq_abs]; simp only [abs_mul]; ring
    _ ≤ |χ x| * ((‖gradient χ x‖ * (2 * K)) * (K * (2 * K))) := hh
    _ = _ := by ring

/-- The complete boundary work is paid by the same original full-fluid
annular bound, without an additional mean-flow hypothesis. -/
theorem mixed_boundary_le_annulus {u : VelocityField} {a b r t ρ R K : ℝ}
    (hu : ContDiffOn ℝ 1 u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r) (hK : 0 ≤ K)
    (hsource : ∀ x ∈ closedBall (0 : Space) R \ ball (0 : Space) ρ,
      ‖u (t, x)‖ ≤ K ∧ ‖fderiv ℝ (fun y => u (t, y)) x‖ ≤ K)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R)
    (hsgrad : tsupport (gradient χ) ⊆ closedBall (0 : Space) R \ ball (0 : Space) ρ) :
    let V := meanVel (fun y => u (t, y))
    |mixedBoundary χ V| ≤ 4 * K ^ 3 * productCost χ := by
  let V := meanVel (fun y => u (t, y))
  have hb := original_mean_fluctuation_bounds hu ht hR hRr hK hsource
  have hc : HasCompactSupport χ :=
    (isCompact_closedBall (0 : Space) R).of_isClosed_subset (isClosed_tsupport _) hsχ
  have hprod : Integrable (fun x => |χ x| * ‖gradient χ x‖) :=
    (hχ.continuous.abs.mul (contDiff_gradient hχ).continuous.norm).integrable_of_hasCompactSupport
      hc.abs.mul_right
  have hpoint (x : Space) :
      ‖χ x * partialDerivative χ 2 x * (curlField V x) 2 * ⟪V x, axialCurl V x⟫_ℝ‖ ≤
        (4 * K ^ 3) * (|χ x| * ‖gradient χ x‖) := by
    by_cases hx : x ∈ tsupport (gradient χ)
    · have hf := hb x (hsgrad hx)
      exact point_bound hK hf.1 hf.2.1 hf.2.2.2.2.2
    · have hz := image_eq_zero_of_notMem_tsupport hx
      have hd : partialDerivative χ 2 x = 0 := by
        rw [← EulerMeanHarmonic.gradient_coordinate, hz]
        rfl
      simp only [hd, hz, mul_zero, zero_mul, norm_zero, le_refl]
  have hh := norm_integral_le_of_norm_le (hprod.const_mul (4 * K ^ 3))
    (Filter.Eventually.of_forall hpoint)
  rw [integral_const_mul] at hh
  exact hh

/-- All mixed cutoff costs are paid from the original full fluid.
Only the separate annular terms depend on the cutoff; the principal
vorticity coefficients depend solely on the chosen diffusion allocation. -/
theorem mixed_stretching_with_annular_costs {u : VelocityField} {a b r t ρ R K m α : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r)
    (hdiv : ∀ x ∈ ball (0 : Space) r, spatialDivergence u t x = 0)
    (hK : 0 ≤ K)
    (hsource : ∀ x ∈ closedBall (0 : Space) R \ ball (0 : Space) ρ,
      ‖u (t, x)‖ ≤ K ∧ ‖fderiv ℝ (fun y => u (t, y)) x‖ ≤ K)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R)
    (hsgrad : tsupport (gradient χ) ⊆ closedBall (0 : Space) R \ ball (0 : Space) ρ)
    (hm : 0 ≤ m) (hα : 0 < α)
    (hw : ∀ x ∈ tsupport χ, ‖swirl (meanVel (fun y => u (t, y))) x‖ ≤ m) :
    let V := meanVel (fun y => u (t, y))
    |mixedStretching χ V| ≤ α * vorticityGradientEnergy χ V +
      (25 / (4 * α)) * m ^ 2 * vorticityEnergy χ V +
      (10 / α) * m ^ 2 * (K ^ 2 * squareCost χ) +
      (24 * α / 5) * (K ^ 2 * squareCost χ) + 8 * K ^ 3 * productCost χ := by
  have hb := mixed_stretching_on_cylinder hu ht hR hRr hdiv hχ hsχ hm hα hw
  have hc := original_cutoff_cost_bounds (hu.of_le (by simp)) ht hR hRr hK hsource hχ hsχ hsgrad
  have hB := mixed_boundary_le_annulus (hu.of_le (by simp)) ht hR hRr hK hsource hχ hsχ hsgrad
  have h0 := mul_le_mul_of_nonneg_left hc.1 (show 0 ≤ (10 / α) * m ^ 2 by positivity)
  have h1 := mul_le_mul_of_nonneg_left hc.2.1 (show 0 ≤ 8 * α / 5 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hB (show (0 : ℝ) ≤ 2 by norm_num)
  dsimp only at hb hc hB h0 h1 h2
  nlinarith

end Mettapedia.FluidDynamics.NavierStokes.CIVMixedAnnularPayment
