import MettapediaNS.CIVMixedStretchingYoung
import MettapediaNS.CIVAngularSmooth
import MettapediaNS.CIVLocalDivCurl

/-!
# Signed mixed stretching of the original local angular mean

The spatial estimate applies to the original fluid's own angular mean.
A smooth extension has the same derivative germs on one physical open
neighbourhood. It is not required to solve a fluid equation elsewhere.
Every energy and cutoff remainder in the conclusion belongs to the
original mean, with universal principal coefficients.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVLocalMixedStretching

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
  (VelocityField SpaceTime spatialDivergence)
open SwirlBudget AveragedSwirl CIVAngularMean CIVAngularEquation CIVAngularLocal CIVAngularSmooth
open CIVAngularCurl CIVAngularTensor CIVAxialCurl CIVMeridionalReflection
open CIVLocalQuadraticBound CIVMixedStretchingIBP CIVMixedStretchingYoung
open EulerSmoothLimit EulerMeanVectorIdentities EulerVectorCalculus
open scoped Topology ContDiff InnerProductSpace

/-- A common physical neighbourhood preserves the original mean and
its swirl, while the constructed extension has exact global rotation
covariance. No equation outside the physical cylinder is required. -/
theorem exists_extension {u : VelocityField} {a b r t R : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r) :
    let V := meanVel (fun y => u (t, y))
    ∃ O : Set Space, IsOpen O ∧ closedBall (0 : Space) R ⊆ O ∧ O ⊆ ball (0 : Space) r ∧
      ∃ E : Space → Space, ContDiff ℝ ∞ E ∧
        (∀ θ x, E (rot θ x) = rot θ (E x)) ∧ EqOn V E O ∧ EqOn (swirl V) (swirl E) O := by
  let V := meanVel (fun y => u (t, y))
  let α := (a + t) / 2
  let β := (t + b) / 2
  have ha : a < α := by dsimp [α]; linarith [ht.1]
  have hab : α < β := by dsimp [α, β]; linarith [ht.1, ht.2]
  have hb : β < b := by dsimp [β]; linarith [ht.2]
  have hta : α ≤ t := by dsimp [α]; linarith [ht.1]
  have htb : t ≤ β := by dsimp [β]; linarith [ht.2]
  obtain ⟨Q, ho, hi, hs, hr, g, hg, hug⟩ :=
    CIVLocalCutoff.exists_inner_cylinder_extension (⊤ : ℕ∞) hu ha hab hb hR hRr
  let B : Set Space := {x | (t, x) ∈ Q}
  let O : Set Space := B ∩ reflect ⁻¹' B
  let E := meanVel (fun y => g (t, y))
  have hB : IsOpen B := ho.preimage (continuous_const.prodMk continuous_id)
  have hO : IsOpen O := hB.inter (hB.preimage reflectCLM.continuous)
  have hinner : closedBall (0 : Space) R ⊆ O := by
    intro x hx
    have hxR : reflect x ∈ closedBall (0 : Space) R := by
      simpa only [mem_closedBall_zero_iff, norm_reflect] using hx
    exact ⟨hi ⟨⟨hta, htb⟩, hx⟩, hi ⟨⟨hta, htb⟩, hxR⟩⟩
  have hmean : EqOn (meanVelocity u) (meanVelocity g) Q := meanVelocity_eqOn hr hug
  have heq : EqOn V E B := by
    intro x hx
    change meanVelocity u (t, x) = meanVelocity g (t, x)
    exact hmean hx
  have hE : ContDiff ℝ ∞ E := by
    have hm : ContDiff ℝ ∞ (meanVelocity g) := meanVelocity_contDiff (n := ⊤) hg
    exact hm.comp (f := fun y : Space => (t, y)) (contDiff_const.prodMk contDiff_id)
  have hg0 : Continuous (fun y : Space => g (t, y)) :=
    hg.continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨O, hO, hinner, (fun x hx => (hs hx.1).2), E, hE,
    (fun θ x => meanVel_rot hg0 θ x), (fun x hx => heq hx.1), ?_⟩
  intro x hx
  change (1 / 2 : ℝ) • (V x - reflect (V (reflect x))) =
    (1 / 2 : ℝ) • (E x - reflect (E (reflect x)))
  rw [heq hx.1, heq hx.2]

private theorem germ {O : Set Space} {V E : Space → Space}
    (hO : IsOpen O) (he : EqOn V E O) {x : Space} (hx : x ∈ O) : V =ᶠ[𝓝 x] E :=
  Filter.mem_of_superset (hO.mem_nhds hx) (fun _ h => he h)

private theorem curl_eq {V E : Space → Space} {x : Space}
    (h : V =ᶠ[𝓝 x] E) : curlField V x = curlField E x := by
  rw [← curlLinear_fderiv, ← curlLinear_fderiv, h.fderiv_eq]

private theorem gradient_zero {χ : Space → ℝ} {x : Space} (hx : x ∉ tsupport χ) :
    gradient χ x = 0 := by
  ext i
  rw [EulerMeanHarmonic.gradient_coordinate]
  unfold partialDerivative
  rw [fderiv_of_notMem_tsupport ℝ hx]
  simp

private theorem cutoff_costs_congr {χ : Space → ℝ} {V E : Space → Space}
    (h : ∀ x ∈ tsupport χ, V =ᶠ[𝓝 x] E) :
    cutoffVelocityEnergy χ V = cutoffVelocityEnergy χ E ∧
      cutoffDerivativeEnergy χ V = cutoffDerivativeEnergy χ E := by
  constructor
  · apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ tsupport χ
    · rw [(h x hx).eq_of_nhds]
    · rw [gradient_zero hx]
      simp
  · apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ tsupport χ
    · simp only [derivativeSq, (h x hx).fderiv_eq]
    · rw [gradient_zero hx]
      simp

private theorem mixed_costs_congr {χ : Space → ℝ} {V E : Space → Space}
    (h : ∀ x ∈ tsupport χ, V =ᶠ[𝓝 x] E) :
    mixedStretching χ V = mixedStretching χ E ∧ mixedBoundary χ V = mixedBoundary χ E := by
  constructor
  · apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ tsupport χ
    · simp only [curl_eq (h x hx), vectorPartial, axialCurl, (h x hx).fderiv_eq]
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp
  · apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ tsupport χ
    · simp only [curl_eq (h x hx), (h x hx).eq_of_nhds, axialCurl, (h x hx).fderiv_eq]
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp

/-- Both observations are genuine integrable functions of the original
local mean, including its actual derivative and axial-component curl. -/
theorem mixed_integrable_on_cylinder {u : VelocityField} {a b r t R : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R) :
    let V := meanVel (fun y => u (t, y))
    Integrable (fun x => χ x ^ 2 * (curlField V x) 2 *
      ⟪vectorPartial V 2 x, axialCurl V x⟫_ℝ) ∧
    Integrable (fun x => χ x * partialDerivative χ 2 x * (curlField V x) 2 *
      ⟪V x, axialCurl V x⟫_ℝ) := by
  let V := meanVel (fun y => u (t, y))
  obtain ⟨O, ho, hi, _, E, hE, _, hVE, _⟩ := exists_extension hu ht hR hRr
  have hj (x : Space) (hx : x ∈ tsupport χ) : E =ᶠ[𝓝 x] V :=
    (germ ho hVE (hi (hsχ hx))).symm
  have hc : HasCompactSupport χ :=
    (isCompact_closedBall (0 : Space) R).of_isClosed_subset (isClosed_tsupport _) hsχ
  have hC := CIVWeightedCurlIBP.curlField_smooth hE
  have hH := (axialCurl_smooth hE).continuous
  have hΩ : Continuous (fun x => (curlField E x) 2) :=
    (EuclideanSpace.proj 2).continuous.comp hC.continuous
  have hDz := (vectorPartial_smooth E hE 2).continuous
  have hDχ : Continuous (fun x => partialDerivative χ 2 x) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hI : Integrable (fun x => χ x * (χ x * (curlField E x) 2 *
      ⟪vectorPartial E 2 x, axialCurl E x⟫_ℝ)) :=
    (hχ.continuous.mul ((hχ.continuous.mul hΩ).mul (hDz.inner hH))).integrable_of_hasCompactSupport
      hc.mul_right
  have hB : Integrable (fun x => χ x * (partialDerivative χ 2 x * (curlField E x) 2 *
      ⟪E x, axialCurl E x⟫_ℝ)) :=
    (hχ.continuous.mul ((hDχ.mul hΩ).mul (hE.continuous.inner hH))).integrable_of_hasCompactSupport
      hc.mul_right
  constructor
  · apply hI.congr
    filter_upwards [] with x
    by_cases hx : x ∈ tsupport χ
    · simp only [curl_eq (hj x hx), vectorPartial, axialCurl, (hj x hx).fderiv_eq]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp
  · apply hB.congr
    filter_upwards [] with x
    by_cases hx : x ∈ tsupport χ
    · simp only [curl_eq (hj x hx), (hj x hx).eq_of_nhds, axialCurl, (hj x hx).fderiv_eq]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp

/-- The original local mean's signed mixed stretching is paid by its
own vorticity energies and literal cutoff costs. No equation or global
regularity outside the physical cylinder is assumed. -/
theorem mixed_stretching_on_cylinder {u : VelocityField} {a b r t R : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r)
    (hdiv : ∀ x ∈ ball (0 : Space) r, spatialDivergence u t x = 0)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R)
    {m α : ℝ} (hm : 0 ≤ m) (hα : 0 < α)
    (hw : ∀ x ∈ tsupport χ, ‖swirl (meanVel (fun y => u (t, y))) x‖ ≤ m) :
    let V := meanVel (fun y => u (t, y))
    |mixedStretching χ V| ≤ α * vorticityGradientEnergy χ V +
      (25 / (4 * α)) * m ^ 2 * vorticityEnergy χ V +
      (10 / α) * m ^ 2 * cutoffVelocityEnergy χ V +
      (8 * α / 5) * cutoffDerivativeEnergy χ V + 2 * |mixedBoundary χ V| := by
  let V := meanVel (fun y => u (t, y))
  obtain ⟨O, ho, hi, hs, E, hE, hrot, hVE, hSE⟩ := exists_extension hu ht hR hRr
  have hj (x : Space) (hx : x ∈ O) : V =ᶠ[𝓝 x] E := germ ho hVE hx
  have hsO : tsupport χ ⊆ O := fun x hx => hi (hsχ hx)
  have hc : HasCompactSupport χ :=
    (isCompact_closedBall (0 : Space) R).of_isClosed_subset (isClosed_tsupport _) hsχ
  have hEdiv (x : Space) (hx : x ∈ O) : divergence E x = 0 := by
    rw [divergence_eq_coordinate_sum, ← (hj x hx).fderiv_eq]
    change spatialDivergence (meanVelocity u) t x = 0
    exact mean_incompressible_on_cylinder (hu.of_le (by simp)) ht
      (mem_ball_zero_iff.mp (hs hx)) hdiv
  have hEswirl (x : Space) (hx : x ∈ tsupport χ) : ‖swirl E x‖ ≤ m := by
    rw [← hSE (hsO hx)]
    exact hw x hx
  have hg := mixed_stretching_le_vorticity χ E hχ hc hE hrot ho hsO hEdiv hm hα hEswirl
  have hY := vorticityEnergy_congr (fun x hx => hj x (hsO hx))
  have hM := vorticityGradientEnergy_congr (fun x hx => hj x (hsO hx))
  have hR := cutoff_costs_congr (fun x hx => hj x (hsO hx))
  have hI := mixed_costs_congr (fun x hx => hj x (hsO hx))
  change |mixedStretching χ V| ≤ _
  rw [hI.1, hI.2, hY, hM, hR.1, hR.2]
  exact hg

end Mettapedia.FluidDynamics.NavierStokes.CIVLocalMixedStretching
