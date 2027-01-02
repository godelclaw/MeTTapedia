import MettapediaNS.CIVQuadraticAbsorption
import MettapediaNS.CIVLocalAngularStretching

/-!
# The full local angular stretching perturbation estimate

Both defects are retained: quadratic fluctuation-vorticity stretching
and full-vorticity fluctuation strain. Principal constants are independent
of the cutoff. All boundary costs remain literal spatial observations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVQuadraticPerturbation

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
  (VelocityField SpaceTime coordinateVector spatialDivergence)
open SwirlBudget AveragedSwirl CIVAngularMean CIVAngularCurl
open CIVAngularTensor CIVCutoffDivCurl CIVLocalQuadraticBound CIVQuadraticAbsorption
open EulerSmoothLimit
open scoped Topology ContDiff InnerProductSpace

/-- The original preterminal local curl has genuinely integrable weighted
energy; no global integrability or terminal bound is inserted. -/
theorem local_vorticityEnergy_integrable {u : VelocityField} {a b r t R : ℝ}
    (hu : ContDiffOn ℝ 1 u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r)
    {χ : Space → ℝ} (hχ : Continuous χ) (hsχ : tsupport χ ⊆ closedBall (0 : Space) R) :
    Integrable (fun x => χ x ^ 2 * ‖curlField (fun y => u (t, y)) x‖ ^ 2) := by
  let α := (a + t) / 2
  let β := (t + b) / 2
  have ha : a < α := by dsimp [α]; linarith [ht.1]
  have hab : α < β := by dsimp [α, β]; linarith [ht.1, ht.2]
  have hb : β < b := by dsimp [β]; linarith [ht.2]
  have hta : α ≤ t := by dsimp [α]; linarith [ht.1]
  have htb : t ≤ β := by dsimp [β]; linarith [ht.2]
  obtain ⟨O, ho, hi, _, _, g, hg, hug⟩ :=
    CIVLocalCutoff.exists_inner_cylinder_extension 1 hu ha hab hb hR hRr
  let U := fun y => u (t, y)
  let G := fun y => g (t, y)
  have hG : ContDiff ℝ 1 G := hg.comp (contDiff_const.prodMk contDiff_id)
  have he : (fun x => χ x ^ 2 * ‖curlField U x‖ ^ 2) =
      fun x => χ x ^ 2 * ‖curlField G x‖ ^ 2 := by
    funext x
    by_cases hx : x ∈ tsupport χ
    · have hm : ∀ᶠ y in 𝓝 x, (t, y) ∈ O :=
        (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
          (ho.mem_nhds (hi ⟨⟨hta, htb⟩, hsχ hx⟩))
      have huG : U =ᶠ[𝓝 x] G := hm.mono (fun y hy => hug hy)
      rw [← curlLinear_fderiv, ← curlLinear_fderiv, huG.fderiv_eq]
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp
  change Integrable (fun x => χ x ^ 2 * ‖curlField U x‖ ^ 2)
  rw [he]
  exact weighted_integrable hχ
    ((isCompact_closedBall (0 : Space) R).of_isClosed_subset (isClosed_tsupport _) hsχ)
    ((continuous_curlField hG).norm.pow 2)

/-- The direct strain price uses the actual operator derivative, with
coefficient one, and requires the original weighted energy integrable. -/
theorem quadratic_stretching_le_strain (χ : Space → ℝ) (V W : Space → Space)
    {d : ℝ} (hd : 0 ≤ d)
    (hY : Integrable (fun x => χ x ^ 2 * ‖curlField W x‖ ^ 2))
    (hD : ∀ x ∈ tsupport χ, ‖fderiv ℝ V x‖ ≤ d) :
    |quadraticStretching χ V W| ≤ d * vorticityEnergy χ W := by
  have hh := norm_integral_le_of_norm_le
    (f := fun x => χ x ^ 2 * ⟪curlField W x, fderiv ℝ V x (curlField W x)⟫_ℝ)
    (hY.const_mul ‖d‖) (Filter.Eventually.of_forall (fun x => by
    by_cases hx : x ∈ tsupport χ
    · have hi := abs_real_inner_le_norm (curlField W x) (fderiv ℝ V x (curlField W x))
      have hop := (fderiv ℝ V x).le_opNorm (curlField W x)
      have hn := mul_le_mul_of_nonneg_right (hD x hx) (norm_nonneg (curlField W x))
      have hs : |⟪curlField W x, fderiv ℝ V x (curlField W x)⟫_ℝ| ≤ d * ‖curlField W x‖ ^ 2 := by
        calc
          _ ≤ ‖curlField W x‖ * (d * ‖curlField W x‖) :=
            hi.trans (mul_le_mul_of_nonneg_left (hop.trans hn) (norm_nonneg _))
          _ = _ := by ring
      have ht := mul_le_mul_of_nonneg_left hs (sq_nonneg (χ x))
      simpa only [Real.norm_eq_abs, abs_of_nonneg hd, abs_mul, abs_sq, mul_assoc, mul_left_comm] using ht
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp))
  rw [integral_const_mul] at hh
  simpa only [quadraticStretching, vorticityEnergy, Real.norm_eq_abs, abs_of_nonneg hd] using hh

/-- Full original-fluid versus actual-mean stretching, with universal
diffusion and amplitude coefficients and every cutoff cost explicit. -/
theorem full_stretching_perturbation_on_cylinder {u : VelocityField} {a b r t R m d α : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r)
    (hdiv : ∀ x ∈ ball (0 : Space) r, spatialDivergence u t x = 0)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχrot : ∀ θ y, χ (rot θ y) = χ y)
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R)
    (hm : 0 ≤ m) (hd : 0 ≤ d) (hα : 0 < α)
    (hwm : ∀ x ∈ tsupport χ, ‖u (t, x) - meanVel (fun y => u (t, y)) x‖ ≤ m)
    (hwd : ∀ x ∈ tsupport χ,
      ‖fderiv ℝ (fun y => u (t, y) - meanVel (fun z => u (t, z)) y) x‖ ≤ d) :
    let U := fun y => u (t, y)
    let V := meanVel U
    let W := fun y => U y - V y
    |quadraticStretching χ U U - quadraticStretching χ V V| ≤
      α * vorticityGradientEnergy χ U + (d + (450 / α) * m ^ 2) * vorticityEnergy χ U +
        (720 / α) * m ^ 2 * cutoffVelocityEnergy χ V +
        (8 * α / 5) * cutoffDerivativeEnergy χ V + 2 * |boundaryWork χ V W| := by
  let U := fun y => u (t, y)
  let V := meanVel U
  let W := fun y => U y - V y
  have hsplit := CIVLocalAngularStretching.weighted_stretching_integral_split_on_cylinder
    (hu.of_le (by simp)) ht hR hRr hχ.continuous hχrot
  simp only [weighted_setIntegral_eq hsχ] at hsplit
  change quadraticStretching χ U U = quadraticStretching χ V V +
    quadraticStretching χ V W + quadraticStretching χ W U at hsplit
  have hQ := mean_quadratic_absorption_on_cylinder hu ht hR hRr hdiv hχ hχrot hsχ hm hα hwm
  have hY := local_vorticityEnergy_integrable (hu.of_le (by simp)) ht hR hRr hχ.continuous hsχ
  have hS := quadratic_stretching_le_strain χ W U hd hY hwd
  change |quadraticStretching χ U U - quadraticStretching χ V V| ≤ _
  calc
    _ = |quadraticStretching χ V W + quadraticStretching χ W U| := by
      rw [hsplit, add_sub_right_comm, add_sub_cancel_left]
    _ ≤ |quadraticStretching χ V W| + |quadraticStretching χ W U| := abs_add_le _ _
    _ ≤ _ := by
      have hh := add_le_add hQ hS
      convert! hh using 1
      ring

end Mettapedia.FluidDynamics.NavierStokes.CIVQuadraticPerturbation
