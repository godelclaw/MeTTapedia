import MettapediaNS.CIVLocalQuadraticBound

/-!
# Diffusion absorption for the original quadratic angular defect

The true mean and fluctuation use one original vorticity energy and one
original vorticity-gradient energy. The coefficient of diffusion can be
chosen arbitrarily small; every cutoff contribution remains explicit.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVQuadraticAbsorption

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement (VelocityField SpaceTime)
open SwirlBudget AveragedSwirl CIVAngularMean CIVAngularEquation CIVAngularLocal
open CIVAngularCurl CIVAngularTensor CIVAngularIntegral CIVLocalQuadraticBound
open EulerSmoothLimit
open scoped Topology ContDiff InnerProductSpace

/-- The actual cutoff integrand vanishes outside its physical inner ball. -/
theorem weighted_setIntegral_eq {χ : Space → ℝ} {R : ℝ}
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R) (Q : Space → ℝ) :
    (∫ x in closedBall (0 : Space) R, χ x ^ 2 * Q x) = ∫ x, χ x ^ 2 * Q x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hs : x ∉ tsupport χ := fun h => hx (hsχ h)
  rw [image_eq_zero_of_notMem_tsupport hs]
  simp

private theorem compact_enstrophy_contractions {U : Space → Space}
    (hU : ContDiff ℝ 1 U) {χ : Space → ℝ} (hχc : Continuous χ)
    (hχ : ∀ θ y, χ (rot θ y) = χ y) {R : ℝ}
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R) :
    vorticityEnergy χ (meanVel U) ≤ vorticityEnergy χ U ∧
    vorticityEnergy χ (fun y => U y - meanVel U y) ≤ vorticityEnergy χ U := by
  have hh := weighted_enstrophy_contractions hU hχc hχ R
  simpa only [vorticityEnergy, weighted_setIntegral_eq hsχ] using hh

/-- Both actual local projections retain coefficient one on the entire
weighted integral. No independent mean or derivative tensor is supplied. -/
theorem projections_on_cylinder {u : VelocityField} {a b r t R : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r)
    {χ : Space → ℝ} (hχc : Continuous χ) (hχ : ∀ θ y, χ (rot θ y) = χ y)
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R) :
    let U := fun y => u (t, y)
    let V := meanVel U
    let W := fun y => U y - V y
    (vorticityEnergy χ V ≤ vorticityEnergy χ U ∧ vorticityEnergy χ W ≤ vorticityEnergy χ U) ∧
    (vorticityGradientEnergy χ V ≤ vorticityGradientEnergy χ U ∧
      vorticityGradientEnergy χ W ≤ vorticityGradientEnergy χ U) := by
  let α := (a + t) / 2
  let β := (t + b) / 2
  have ha : a < α := by dsimp [α]; linarith [ht.1]
  have hab : α < β := by dsimp [α, β]; linarith [ht.1, ht.2]
  have hb : β < b := by dsimp [β]; linarith [ht.2]
  have hta : α ≤ t := by dsimp [α]; linarith [ht.1]
  have htb : t ≤ β := by dsimp [β]; linarith [ht.2]
  obtain ⟨O, ho, hi, _, hr, g, hg, hug⟩ :=
    CIVLocalCutoff.exists_inner_cylinder_extension 1 (hu.of_le (by simp)) ha hab hb hR hRr
  let U := fun y => u (t, y)
  let G := fun y => g (t, y)
  let V := meanVel U
  let E := meanVel G
  let W := fun y => U y - V y
  let H := fun y => G y - E y
  have hmean : EqOn (meanVelocity u) (meanVelocity g) O := meanVelocity_eqOn hr hug
  have hjet (x : Space) (hx : x ∈ tsupport χ) :
      U =ᶠ[𝓝 x] G ∧ V =ᶠ[𝓝 x] E ∧ W =ᶠ[𝓝 x] H := by
    have hm : ∀ᶠ y in 𝓝 x, (t, y) ∈ O :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (ho.mem_nhds (hi ⟨⟨hta, htb⟩, hsχ hx⟩))
    have h0 : U =ᶠ[𝓝 x] G := hm.mono (fun y hy => hug hy)
    have h1 : V =ᶠ[𝓝 x] E := by
      apply hm.mono
      intro y hy
      change meanVelocity u (t, y) = meanVelocity g (t, y)
      exact hmean hy
    exact ⟨h0, h1, h0.sub h1⟩
  have hG : ContDiff ℝ 1 G := hg.comp (contDiff_const.prodMk contDiff_id)
  have hy := compact_enstrophy_contractions hG hχc hχ hsχ
  have h0 : vorticityEnergy χ U = vorticityEnergy χ G :=
    vorticityEnergy_congr (fun x hx => (hjet x hx).1)
  have h1 : vorticityEnergy χ V = vorticityEnergy χ E :=
    vorticityEnergy_congr (fun x hx => (hjet x hx).2.1)
  have h2 : vorticityEnergy χ W = vorticityEnergy χ H :=
    vorticityEnergy_congr (fun x hx => (hjet x hx).2.2)
  change vorticityEnergy χ E ≤ vorticityEnergy χ G ∧
    vorticityEnergy χ H ≤ vorticityEnergy χ G at hy
  rw [← h0, ← h1, ← h2] at hy
  have hm := CIVLocalAngularTensor.vorticityGradient_contractions_on_cylinder
    (hu.of_le (by simp)) ht hR hRr hχc hχ
  refine ⟨hy, ?_⟩
  simpa only [vorticityGradientEnergy, weighted_setIntegral_eq hsχ] using hm

/-- An arbitrarily small part of the original vorticity-gradient energy
pays the quadratic defect. All remaining cutoff costs are literal. -/
theorem mean_quadratic_absorption_on_cylinder {u : VelocityField} {a b r t R m α : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r)
    (hdiv : ∀ x ∈ ball (0 : Space) r,
      _root_.NavierStokes.ProblemStatement.spatialDivergence u t x = 0)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχrot : ∀ θ y, χ (rot θ y) = χ y)
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R)
    (hm : 0 ≤ m) (hα : 0 < α)
    (hwm : ∀ x ∈ tsupport χ, ‖u (t, x) - meanVel (fun y => u (t, y)) x‖ ≤ m) :
    let U := fun y => u (t, y)
    let V := meanVel U
    let W := fun y => U y - V y
    |quadraticStretching χ V W| ≤
      α * vorticityGradientEnergy χ U + (450 / α) * m ^ 2 * vorticityEnergy χ U +
        (720 / α) * m ^ 2 * cutoffVelocityEnergy χ V +
        (8 * α / 5) * cutoffDerivativeEnergy χ V + 2 * |boundaryWork χ V W| := by
  have hp : 0 < α / 5 := by positivity
  have hb := mean_bound_on_cylinder hu ht hR hRr hdiv hχ hsχ hm hp hwm
  have hproj := projections_on_cylinder hu ht hR hRr hχ.continuous hχrot hsχ
  dsimp only at hb hproj ⊢
  let U := fun y => u (t, y)
  let V := meanVel U
  let W := fun y => U y - V y
  have hM : 4 * vorticityGradientEnergy χ V + vorticityGradientEnergy χ W ≤
      5 * vorticityGradientEnergy χ U := by linarith [hproj.2.1, hproj.2.2]
  have hY : vorticityEnergy χ W + 4 * vorticityEnergy χ V ≤ 5 * vorticityEnergy χ U := by
    linarith [hproj.1.1, hproj.1.2]
  have hc : 18 / (α / 5) = 90 / α := by field_simp; ring
  rw [hc] at hb
  have hM' := mul_le_mul_of_nonneg_left (add_le_add hM (le_refl (8 * cutoffDerivativeEnergy χ V))) hp.le
  have hY' := mul_le_mul_of_nonneg_left (add_le_add hY (le_refl (8 * cutoffVelocityEnergy χ V)))
    (show 0 ≤ (90 / α) * m ^ 2 by positivity)
  have hh := hb.trans (add_le_add (add_le_add hM' hY') (le_refl (2 * |boundaryWork χ V W|)))
  convert! hh using 1
  ring

end Mettapedia.FluidDynamics.NavierStokes.CIVQuadraticAbsorption
