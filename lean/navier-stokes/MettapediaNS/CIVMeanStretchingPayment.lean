import MettapediaNS.CIVMeanPointwise
import MettapediaNS.CIVMixedAnnularPayment
import MettapediaNS.CIVAnnularPerturbation

/-!
# Complete physical-volume mean stretching with explicit cutoff costs

The pointwise law includes the axis and retains the signed mixed term.
It is integrated over physical volume before the mixed payment is used.
The resulting principal coefficients are independent of the cutoff.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVMeanStretchingPayment

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement (VelocityField SpaceTime spatialDivergence)
open SwirlBudget AveragedSwirl CIVAngularEquation CIVAngularCurl CIVAngularTensor
open CIVAxialCurl CIVMeridionalReflection CIVMixedStretchingIBP CIVLocalMixedStretching
open CIVMeanPointwise CIVLocalQuadraticBound CIVRecedingPhysicalObservers
open CIVCutoffDivCurl CIVQuadraticIntegralBound
open EulerSmoothLimit EulerMeanVectorIdentities EulerVectorCalculus
open scoped Topology ContDiff InnerProductSpace

private theorem curl_germ {V E : Space → Space} {x : Space}
    (h : V =ᶠ[𝓝 x] E) : curlField V =ᶠ[𝓝 x] curlField E := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  rw [← curlLinear_fderiv, ← curlLinear_fderiv, hy]

private theorem derivativeSq_germ {V E : Space → Space} {x : Space}
    (h : V =ᶠ[𝓝 x] E) : derivativeSq V x = derivativeSq E x := by
  simp only [derivativeSq, h.fderiv_eq]

/-- The full stretching and the two vorticity energies are integrable
observations of the original local mean. -/
theorem observations_integrable {u : VelocityField} {a b r t R : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R) :
    let V := meanVel (fun y => u (t, y))
    Integrable (fun x => χ x ^ 2 * ⟪curlField V x, fderiv ℝ V x (curlField V x)⟫_ℝ) ∧
      Integrable (fun x => χ x ^ 2 * ‖curlField V x‖ ^ 2) ∧
      Integrable (fun x => χ x ^ 2 * derivativeSq (curlField V) x) := by
  let V := meanVel (fun y => u (t, y))
  obtain ⟨O, ho, hi, _, E, hE, _, hVE, _⟩ := exists_extension hu ht hR hRr
  have hj (x : Space) (hx : x ∈ tsupport χ) : E =ᶠ[𝓝 x] V := by
    have hh : V =ᶠ[𝓝 x] E :=
      Filter.mem_of_superset (ho.mem_nhds (hi (hsχ hx))) (fun _ h => hVE h)
    exact hh.symm
  have hc : HasCompactSupport χ :=
    (isCompact_closedBall (0 : Space) R).of_isClosed_subset (isClosed_tsupport _) hsχ
  have hC := CIVWeightedCurlIBP.curlField_smooth hE
  have hI : Integrable (fun x => χ x ^ 2 *
      ⟪curlField E x, fderiv ℝ E x (curlField E x)⟫_ℝ) :=
    weighted_integrable hχ.continuous hc
      (hC.continuous.inner ((hE.continuous_fderiv (by simp)).clm_apply hC.continuous))
  have hY : Integrable (fun x => χ x ^ 2 * ‖curlField E x‖ ^ 2) :=
    weighted_integrable hχ.continuous hc (hC.continuous.norm.pow 2)
  have hM : Integrable (fun x => χ x ^ 2 * derivativeSq (curlField E) x) :=
    weighted_integrable hχ.continuous hc (continuous_derivativeSq (hC.of_le (by simp)))
  refine ⟨hI.congr ?_, hY.congr ?_, hM.congr ?_⟩
  · filter_upwards [] with x
    by_cases hx : x ∈ tsupport χ
    · rw [(curl_germ (hj x hx)).eq_of_nhds, (hj x hx).fderiv_eq]
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp
  · filter_upwards [] with x
    by_cases hx : x ∈ tsupport χ
    · rw [(curl_germ (hj x hx)).eq_of_nhds]
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp
  · filter_upwards [] with x
    by_cases hx : x ∈ tsupport χ
    · rw [derivativeSq_germ (curl_germ (hj x hx))]
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp

private theorem integrated_pointwise {u : VelocityField} {a b r t R G m p : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r)
    (hG : ∀ ρ Z : ℝ, 0 ≤ ρ → ‖!₂[ρ, 0, Z]‖ ≤ R →
      physicalMeridionalSize (meanVelocity u) (t, (ρ, Z)) ≤ G)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R)
    (hm : 0 ≤ m) (hp : 0 < p)
    (hw : ∀ x ∈ tsupport χ, ‖swirl (meanVel (fun y => u (t, y))) x‖ ≤ m) :
    let V := meanVel (fun y => u (t, y))
    quadraticStretching χ V V ≤ p * vorticityGradientEnergy χ V +
      (G + m ^ 2 / p) * vorticityEnergy χ V + mixedStretching χ V := by
  let V := meanVel (fun y => u (t, y))
  have hi := observations_integrable hu ht hR hRr hχ hsχ
  have hJ := (mixed_integrable_on_cylinder hu ht hR hRr hχ hsχ).1
  have hb : Integrable (fun x => p * (χ x ^ 2 * derivativeSq (curlField V) x) +
      (G + m ^ 2 / p) * (χ x ^ 2 * ‖curlField V x‖ ^ 2) +
      χ x ^ 2 * (curlField V x) 2 * ⟪vectorPartial V 2 x, axialCurl V x⟫_ℝ) :=
    ((hi.2.2.const_mul p).add (hi.2.1.const_mul (G + m ^ 2 / p))).add hJ
  have hpoint (x : Space) : χ x ^ 2 * ⟪curlField V x, fderiv ℝ V x (curlField V x)⟫_ℝ ≤
      p * (χ x ^ 2 * derivativeSq (curlField V) x) +
      (G + m ^ 2 / p) * (χ x ^ 2 * ‖curlField V x‖ ^ 2) +
      χ x ^ 2 * (curlField V x) 2 * ⟪vectorPartial V 2 x, axialCurl V x⟫_ℝ := by
    by_cases hx : x ∈ tsupport χ
    · have hh := mul_le_mul_of_nonneg_left
        (pointwise_on_cylinder hu ht hR hRr hG hm hp (hsχ hx) (hw x hx)) (sq_nonneg (χ x))
      convert! hh using 1
      ring
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp
  have hh := integral_mono hi.1 hb hpoint
  have h0 := integral_add (hi.2.2.const_mul p) (hi.2.1.const_mul (G + m ^ 2 / p))
  have h1 := integral_add ((hi.2.2.const_mul p).add (hi.2.1.const_mul (G + m ^ 2 / p))) hJ
  simp only [Pi.add_apply] at h0 h1
  rw [h1, h0, integral_const_mul, integral_const_mul] at hh
  exact hh

/-- The complete signed mean stretching has universal principal
coefficients. Every remainder belongs to the original actual mean. -/
theorem mean_stretching_on_cylinder {u : VelocityField} {a b r t R G m α : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r)
    (hdiv : ∀ x ∈ ball (0 : Space) r, spatialDivergence u t x = 0)
    (hG : ∀ ρ Z : ℝ, 0 ≤ ρ → ‖!₂[ρ, 0, Z]‖ ≤ R →
      physicalMeridionalSize (meanVelocity u) (t, (ρ, Z)) ≤ G)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R)
    (hm : 0 ≤ m) (hα : 0 < α)
    (hw : ∀ x ∈ tsupport χ, ‖swirl (meanVel (fun y => u (t, y))) x‖ ≤ m) :
    let V := meanVel (fun y => u (t, y))
    quadraticStretching χ V V ≤ α * vorticityGradientEnergy χ V +
      (G + 29 / (2 * α) * m ^ 2) * vorticityEnergy χ V +
      (20 / α) * m ^ 2 * cutoffVelocityEnergy χ V +
      (4 * α / 5) * cutoffDerivativeEnergy χ V + 2 * |mixedBoundary χ V| := by
  let V := meanVel (fun y => u (t, y))
  have hp : 0 < α / 2 := by positivity
  have h0 := integrated_pointwise hu ht hR hRr hG hχ hsχ hm hp hw
  have h1 := mixed_stretching_on_cylinder hu ht hR hRr hdiv hχ hsχ hm hp hw
  have hI : mixedStretching χ V ≤ (α / 2) * vorticityGradientEnergy χ V +
      (25 / (4 * (α / 2))) * m ^ 2 * vorticityEnergy χ V +
      (10 / (α / 2)) * m ^ 2 * cutoffVelocityEnergy χ V +
      (8 * (α / 2) / 5) * cutoffDerivativeEnergy χ V + 2 * |mixedBoundary χ V| :=
    (le_abs_self _).trans h1
  have hh := h0.trans (add_le_add le_rfl hI)
  change quadraticStretching χ V V ≤ _
  calc
    _ ≤ (α / 2) * vorticityGradientEnergy χ V +
        (G + m ^ 2 / (α / 2)) * vorticityEnergy χ V +
        ((α / 2) * vorticityGradientEnergy χ V +
          (25 / (4 * (α / 2))) * m ^ 2 * vorticityEnergy χ V +
          (10 / (α / 2)) * m ^ 2 * cutoffVelocityEnergy χ V +
          (8 * (α / 2) / 5) * cutoffDerivativeEnergy χ V + 2 * |mixedBoundary χ V|) := hh
    _ = _ := by field_simp [hα.ne']; ring

/-- A constructed allowance pays all cutoff terms from the original
full-fluid annular C1 bound. Its principal constant is shared with the
angular-complement estimate and is independent of the cutoff and K. -/
theorem mean_stretching_with_annular_allowance
    {u : VelocityField} {a b r t ρ R K G m α : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r)
    (hdiv : ∀ x ∈ ball (0 : Space) r, spatialDivergence u t x = 0)
    (hG : ∀ q Z : ℝ, 0 ≤ q → ‖!₂[q, 0, Z]‖ ≤ R →
      physicalMeridionalSize (meanVelocity u) (t, (q, Z)) ≤ G)
    (hK : 0 ≤ K)
    (hsource : ∀ x ∈ closedBall (0 : Space) R \ ball (0 : Space) ρ,
      ‖u (t, x)‖ ≤ K ∧ ‖fderiv ℝ (fun y => u (t, y)) x‖ ≤ K)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R)
    (hsgrad : tsupport (gradient χ) ⊆
      closedBall (0 : Space) R \ ball (0 : Space) ρ)
    (hm : 0 ≤ m) (hα : 0 < α)
    (hw : ∀ x ∈ tsupport χ, ‖swirl (meanVel (fun y => u (t, y))) x‖ ≤ m) :
    let V := meanVel (fun y => u (t, y))
    quadraticStretching χ V V ≤ α * vorticityGradientEnergy χ V +
      CIVAnnularPerturbation.principalConstant α * (G + m ^ 2) *
        (vorticityEnergy χ V + CIVAnnularPerturbation.annularAllowance χ K) +
      CIVAnnularPerturbation.principalConstant α * CIVAnnularPerturbation.annularAllowance χ K := by
  let V := meanVel (fun y => u (t, y))
  let X := K ^ 2 * CIVAnnularCutoffCosts.squareCost χ
  let Z := K ^ 3 * CIVAnnularCutoffCosts.productCost χ
  have hb := mean_stretching_on_cylinder hu ht hR hRr hdiv hG hχ hsχ hm hα hw
  have hc := CIVAnnularCutoffCosts.original_cutoff_cost_bounds
    (hu.of_le (by simp)) ht hR hRr hK hsource hχ hsχ hsgrad
  have hB := CIVMixedAnnularPayment.mixed_boundary_le_annulus
    (hu.of_le (by simp)) ht hR hRr hK hsource hχ hsχ hsgrad
  have h0 := mul_le_mul_of_nonneg_left hc.1 (show 0 ≤ (20 / α) * m ^ 2 by positivity)
  have h1 := mul_le_mul_of_nonneg_left hc.2.1 (show 0 ≤ 4 * α / 5 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hB (show (0 : ℝ) ≤ 2 by norm_num)
  have hraw : quadraticStretching χ V V ≤ α * vorticityGradientEnergy χ V +
      (G + 29 / (2 * α) * m ^ 2) * vorticityEnergy χ V +
      (20 / α) * m ^ 2 * X + (12 * α / 5) * X + 8 * Z := by
    dsimp only [X, Z] at hb hc hB h0 h1 h2 ⊢
    nlinarith
  have hY : 0 ≤ vorticityEnergy χ V :=
    integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hX : 0 ≤ X := mul_nonneg (sq_nonneg _) (CIVAnnularCutoffCosts.squareCost_nonneg χ)
  have hZ : 0 ≤ Z := mul_nonneg (pow_nonneg hK 3) (CIVAnnularCutoffCosts.productCost_nonneg χ)
  have hG0 : 0 ≤ G := by
    have hz : (!₂[(0 : ℝ), 0, 0] : Space) = 0 := by ext i; fin_cases i <;> simp
    have hn : ‖!₂[(0 : ℝ), 0, 0]‖ ≤ R := by simpa only [hz, norm_zero] using hR.le
    have hp : 0 ≤ physicalMeridionalSize (meanVelocity u) (t, (0, 0)) := by
      unfold physicalMeridionalSize
      positivity
    exact hp.trans (hG 0 0 le_rfl hn)
  have h29 : (29 : ℝ) / (2 * α) ≤ 450 / α := by
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * α) hα).2
    nlinarith
  have h20 : (20 : ℝ) / α ≤ 720 / α := div_le_div_of_nonneg_right (by norm_num) hα.le
  have hY' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h29 (sq_nonneg m)) hY
  have hX' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h20 (sq_nonneg m)) hX
  have hX'' := mul_le_mul_of_nonneg_right (show 12 * α / 5 ≤ 24 * α / 5 by linarith) hX
  have hZ' := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ 48 by norm_num) hZ
  have hbig : quadraticStretching χ V V ≤ α * vorticityGradientEnergy χ V +
      (G + (450 / α) * m ^ 2) * vorticityEnergy χ V +
      (720 / α) * m ^ 2 * X + (24 * α / 5) * X + 48 * Z := by
    nlinarith
  have hh := CIVAnnularPerturbation.scalar_bundle hY hX hZ hG0 hα hbig
  simpa only [CIVAnnularPerturbation.annularAllowance, X, Z] using hh

end Mettapedia.FluidDynamics.NavierStokes.CIVMeanStretchingPayment
