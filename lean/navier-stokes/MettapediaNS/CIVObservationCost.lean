import MettapediaNS.CIVLiftedWeakEquation

/-!
# The complete local cost of a spatial observation

All prelimit terms of the CIV lifted equation are tested and bounded on
the support of a compact spatial observation. In particular the axial
viscosity, quadratic swirl source and equation residual are retained.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVObservationCost

open MeasureTheory Set Filter
open CIVPartialDiffusion CIVPotentialLift CIVPotentialRescaling CIVLiftedWeakEquation
open _root_.NavierStokes.AxisymmetricFields (Profile)
open scoped ContDiff NNReal

/-- A local majorant for the derivative of a spatial observation.
`A` bounds squared axial viscosity, `S` the squared swirl, and `G` the
complete lifted residual. `M,L,D` bound the scalar, drift and divergence. -/
def rateDensity (ψ : LiftSpace → ℝ) (M L D A S G : ℝ≥0) (y : LiftSpace) : ℝ :=
  M * (L * ‖fderiv ℝ ψ y‖ + D * |ψ y| +
    |partialLaplacian radialDirection ψ y| +
    A * |directional axialDirection (directional axialDirection ψ) y|) +
    S * |directional axialDirection ψ y| + G * |ψ y|

/-- The cost depends only on the compact test and local uniform bounds. -/
def observationCost (μ : Measure LiftSpace) (ψ : LiftSpace → ℝ)
    (M L D A S G : ℝ≥0) : ℝ := ∫ y, rateDensity ψ M L D A S G y ∂μ

theorem rateDensity_nonneg (ψ : LiftSpace → ℝ) (M L D A S G : ℝ≥0) (y : LiftSpace) :
    0 ≤ rateDensity ψ M L D A S G y := by
  unfold rateDensity
  positivity

theorem observationCost_nonneg (μ : Measure LiftSpace) (ψ : LiftSpace → ℝ)
    (M L D A S G : ℝ≥0) : 0 ≤ observationCost μ ψ M L D A S G :=
  integral_nonneg (rateDensity_nonneg ψ M L D A S G)

theorem rateDensity_integrable {μ : Measure LiftSpace} [μ.IsAddHaarMeasure]
    {ψ : LiftSpace → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (M L D A S G : ℝ≥0) : Integrable (rateDensity ψ M L D A S G) μ := by
  have i0 := (hψ.continuous.integrable_of_hasCompactSupport hc (μ := μ)).abs
  have i1 := ((hψ.continuous_fderiv (by simp)).integrable_of_hasCompactSupport
    (hc.fderiv ℝ) (μ := μ)).norm
  have i2 := ((partialLaplacian_smooth hψ radialDirection).continuous.integrable_of_hasCompactSupport
    (partialLaplacian_compact hc radialDirection) (μ := μ)).abs
  have iz := ((directional_smooth hψ axialDirection).continuous.integrable_of_hasCompactSupport
    (hc.fderiv_apply ℝ axialDirection) (μ := μ)).abs
  have izz := ((directional_smooth (directional_smooth hψ axialDirection) axialDirection).continuous.integrable_of_hasCompactSupport
    ((hc.fderiv_apply ℝ axialDirection).fderiv_apply ℝ axialDirection) (μ := μ)).abs
  exact (((((i1.const_mul L).add (i0.const_mul D)).add i2).add
    (izz.const_mul A)).const_mul M |>.add (iz.const_mul S)).add (i0.const_mul G)

private theorem second_eq_zero {ψ : LiftSpace → ℝ} {y : LiftSpace}
    (hy : y ∉ tsupport ψ) (v : LiftSpace) : directional v (directional v ψ) y = 0 := by
  have hn : y ∉ tsupport (directional v ψ) :=
    fun h => hy (tsupport_fderiv_apply_subset ℝ v h)
  simp [directional, fderiv_of_notMem_tsupport ℝ hn]

/-- Local bounds suffice: outside the test's support all its derivatives
vanish. No global bound or derivative bound for the scalar is required. -/
theorem observation_integrand_abs_le {ψ : LiftSpace → ℝ}
    {q H d R : LiftSpace → ℝ} {b : LiftSpace → LiftSpace}
    {δ : ℝ} (M L D A S G : ℝ≥0) (hδ : δ ^ 2 ≤ A)
    (hq : ∀ y ∈ tsupport ψ, |q y| ≤ M)
    (hb : ∀ y ∈ tsupport ψ, ‖b y‖ ≤ L)
    (hd : ∀ y ∈ tsupport ψ, |d y| ≤ D)
    (hH : ∀ y ∈ tsupport ψ, |H y| ≤ S)
    (hR : ∀ y ∈ tsupport ψ, |R y| ≤ G) (y : LiftSpace) :
    |q y * (fderiv ℝ ψ y (b y) + d y * ψ y + partialLaplacian radialDirection ψ y +
        δ ^ 2 * directional axialDirection (directional axialDirection ψ) y) -
      H y * directional axialDirection ψ y + ψ y * R y| ≤
    rateDensity ψ M L D A S G y := by
  by_cases hy : y ∈ tsupport ψ
  · have ht : |fderiv ℝ ψ y (b y)| ≤ L * ‖fderiv ℝ ψ y‖ := by
      calc
        _ = ‖fderiv ℝ ψ y (b y)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ ψ y‖ * ‖b y‖ := (fderiv ℝ ψ y).le_opNorm _
        _ ≤ ‖fderiv ℝ ψ y‖ * L := mul_le_mul_of_nonneg_left (hb y hy) (norm_nonneg _)
        _ = _ := mul_comm _ _
    have hcorr : |d y * ψ y| ≤ D * |ψ y| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hd y hy) (abs_nonneg _)
    have hz : |δ ^ 2 * directional axialDirection (directional axialDirection ψ) y| ≤
        A * |directional axialDirection (directional axialDirection ψ) y| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg δ)]
      exact mul_le_mul_of_nonneg_right hδ (abs_nonneg _)
    have hh : |H y * directional axialDirection ψ y| ≤ S * |directional axialDirection ψ y| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hH y hy) (abs_nonneg _)
    have hr : |ψ y * R y| ≤ G * |ψ y| := by
      rw [abs_mul, mul_comm (G : ℝ)]
      exact mul_le_mul_of_nonneg_left (hR y hy) (abs_nonneg _)
    have hsum : |fderiv ℝ ψ y (b y) + d y * ψ y + partialLaplacian radialDirection ψ y +
        δ ^ 2 * directional axialDirection (directional axialDirection ψ) y| ≤
        L * ‖fderiv ℝ ψ y‖ + D * |ψ y| + |partialLaplacian radialDirection ψ y| +
        A * |directional axialDirection (directional axialDirection ψ) y| := by
      exact (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht hcorr)) le_rfl)) hz)
    calc
      _ ≤ |q y| * |fderiv ℝ ψ y (b y) + d y * ψ y + partialLaplacian radialDirection ψ y +
          δ ^ 2 * directional axialDirection (directional axialDirection ψ) y| +
          |H y * directional axialDirection ψ y| + |ψ y * R y| := by
        rw [← abs_mul]
        exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ _ := add_le_add (add_le_add
        (mul_le_mul (hq y hy) hsum (abs_nonneg _) M.coe_nonneg) hh) hr
  · have h0 := image_eq_zero_of_notMem_tsupport hy
    have h1 := fderiv_of_notMem_tsupport ℝ hy
    have h2 : partialLaplacian radialDirection ψ y = 0 := by
      simp [partialLaplacian, second_eq_zero hy]
    have hz := second_eq_zero hy axialDirection
    simp only [rateDensity]
    rw [hz]
    simp [h0, h1, h2, directional]

/-- The complete adjoint right-hand side has a finite test-dependent
bound, uniformly for all fields satisfying the same local estimates. -/
theorem observation_integral_abs_le {μ : Measure LiftSpace} [μ.IsAddHaarMeasure]
    {ψ : LiftSpace → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {q H d R : LiftSpace → ℝ} {b : LiftSpace → LiftSpace}
    {δ : ℝ} (M L D A S G : ℝ≥0) (hδ : δ ^ 2 ≤ A)
    (hq : ∀ y ∈ tsupport ψ, |q y| ≤ M)
    (hb : ∀ y ∈ tsupport ψ, ‖b y‖ ≤ L)
    (hd : ∀ y ∈ tsupport ψ, |d y| ≤ D)
    (hH : ∀ y ∈ tsupport ψ, |H y| ≤ S)
    (hR : ∀ y ∈ tsupport ψ, |R y| ≤ G) :
    |∫ y, q y * (fderiv ℝ ψ y (b y) + d y * ψ y + partialLaplacian radialDirection ψ y +
        δ ^ 2 * directional axialDirection (directional axialDirection ψ) y) -
      H y * directional axialDirection ψ y + ψ y * R y ∂μ| ≤
    observationCost μ ψ M L D A S G := by
  calc
    _ ≤ ∫ y, |q y * (fderiv ℝ ψ y (b y) + d y * ψ y + partialLaplacian radialDirection ψ y +
        δ ^ 2 * directional axialDirection (directional axialDirection ψ) y) -
      H y * directional axialDirection ψ y + ψ y * R y| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ)
        (fun y => q y * (fderiv ℝ ψ y (b y) + d y * ψ y + partialLaplacian radialDirection ψ y +
          δ ^ 2 * directional axialDirection (directional axialDirection ψ) y) -
          H y * directional axialDirection ψ y + ψ y * R y)
    _ ≤ _ := integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      (rateDensity_integrable hψ hc M L D A S G)
      (Eventually.of_forall (observation_integrand_abs_le M L D A S G hδ hq hb hd hH hR))

end Mettapedia.FluidDynamics.NavierStokes.CIVObservationCost
