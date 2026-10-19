import MettapediaNS.CIVAngularIntegral
import MettapediaNS.CIVAngularLocal

/-!
# Angular stretching cancellation for the original local fluid

A smooth extension is used only to evaluate derivatives of orbit
integrals. Every velocity, curl, derivative and fluctuation in the final
identity belongs to the original local field. No momentum equation or
regularity outside the physical cylinder is assumed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVLocalAngularStretching

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open SwirlBudget AveragedSwirl CIVAngularMean CIVAngularEquation CIVAngularLocal
open CIVAngularCurl CIVAngularStretching
open scoped Topology ContDiff InnerProductSpace

private theorem curlField_congr_of_eventuallyEq {U V : Space → Space} {x : Space}
    (h : U =ᶠ[𝓝 x] V) : curlField U x = curlField V x := by
  rw [← curlLinear_fderiv, ← curlLinear_fderiv, h.fderiv_eq]

private theorem scalarMean_congr_on_orbit {f g : Space → ℝ} {x : Space}
    (h : ∀ θ, f (rot θ x) = g (rot θ x)) : scalarMean f x = scalarMean g x := by
  unfold scalarMean circleInt
  congr 1
  exact intervalIntegral.integral_congr (fun θ _ => h θ)

/-- The cutoff identity applies to a merely LOCAL smooth physical
field, with its actual local angular mean and actual vorticities. -/
theorem actual_weighted_stretching_split_on_cylinder
    {u : VelocityField} {a b r t : ℝ} {x : Space}
    (hu : ContDiffOn ℝ 1 u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hx : ‖x‖ < r)
    (χ : Space → ℝ) (hχ : ∀ θ y, χ (rot θ y) = χ y) :
    let U := fun y => u (t, y)
    let v := meanVel U
    let w := fun y => U y - v y
    let Ω := curlField U
    let e := curlField v
    let ζ := curlField w
    scalarMean (fun y => χ y ^ 2 * ⟪Ω y, fderiv ℝ U y (Ω y)⟫_ℝ) x =
      χ x ^ 2 * ⟪e x, fderiv ℝ v x (e x)⟫_ℝ +
        scalarMean (fun y => χ y ^ 2 * ⟪ζ y, fderiv ℝ v y (ζ y)⟫_ℝ) x +
        scalarMean (fun y => χ y ^ 2 * ⟪Ω y, fderiv ℝ w y (Ω y)⟫_ℝ) x := by
  obtain ⟨O, ho, hxo, _, hr, g, hg, hug⟩ :=
    CIVLocalCutoff.exists_cylinder_extension 1 hu ht hx
  let U := fun y => u (t, y)
  let G := fun y => g (t, y)
  let v := meanVel U
  let V := meanVel G
  let w := fun y => U y - v y
  let W := fun y => G y - V y
  have hmean : EqOn (meanVelocity u) (meanVelocity g) O := meanVelocity_eqOn hr hug
  have hjet (y : Space) (hy : (t, y) ∈ O) :
      U =ᶠ[𝓝 y] G ∧ v =ᶠ[𝓝 y] V ∧ w =ᶠ[𝓝 y] W := by
    have hm : ∀ᶠ z in 𝓝 y, (t, z) ∈ O :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (ho.mem_nhds hy)
    have h0 : U =ᶠ[𝓝 y] G := hm.mono (fun z hz => hug hz)
    have h1 : v =ᶠ[𝓝 y] V := by
      apply hm.mono
      intro z hz
      change meanVelocity u (t, z) = meanVelocity g (t, z)
      exact hmean hz
    exact ⟨h0, h1, h0.sub h1⟩
  have hj0 := hjet x hxo
  have hjo (θ : ℝ) := hjet (rot θ x) (hr (t, x) hxo θ)
  have hΩ (θ : ℝ) := curlField_congr_of_eventuallyEq (hjo θ).1
  have hζ (θ : ℝ) := curlField_congr_of_eventuallyEq (hjo θ).2.2
  have he := curlField_congr_of_eventuallyEq hj0.2.1
  have hfull : scalarMean (fun y => χ y ^ 2 *
      ⟪curlField U y, fderiv ℝ U y (curlField U y)⟫_ℝ) x =
      scalarMean (fun y => χ y ^ 2 *
        ⟪curlField G y, fderiv ℝ G y (curlField G y)⟫_ℝ) x := by
    apply scalarMean_congr_on_orbit
    intro θ
    rw [hΩ, (hjo θ).1.fderiv_eq]
  have hquad : scalarMean (fun y => χ y ^ 2 *
      ⟪curlField w y, fderiv ℝ v y (curlField w y)⟫_ℝ) x =
      scalarMean (fun y => χ y ^ 2 *
        ⟪curlField W y, fderiv ℝ V y (curlField W y)⟫_ℝ) x := by
    apply scalarMean_congr_on_orbit
    intro θ
    rw [hζ, (hjo θ).2.1.fderiv_eq]
  have hrest : scalarMean (fun y => χ y ^ 2 *
      ⟪curlField U y, fderiv ℝ w y (curlField U y)⟫_ℝ) x =
      scalarMean (fun y => χ y ^ 2 *
        ⟪curlField G y, fderiv ℝ W y (curlField G y)⟫_ℝ) x := by
    apply scalarMean_congr_on_orbit
    intro θ
    rw [hΩ, (hjo θ).2.2.fderiv_eq]
  change scalarMean (fun y => χ y ^ 2 *
    ⟪curlField U y, fderiv ℝ U y (curlField U y)⟫_ℝ) x =
    χ x ^ 2 * ⟪curlField v x, fderiv ℝ v x (curlField v x)⟫_ℝ +
      scalarMean (fun y => χ y ^ 2 *
        ⟪curlField w y, fderiv ℝ v y (curlField w y)⟫_ℝ) x +
      scalarMean (fun y => χ y ^ 2 *
        ⟪curlField U y, fderiv ℝ w y (curlField U y)⟫_ℝ) x
  rw [hfull, hquad, hrest, he, hj0.2.1.fderiv_eq]
  exact actual_weighted_stretching_split
    (hg.comp (contDiff_const.prodMk contDiff_id)) χ hχ x

/-- The actual localized spatial stretching splits on every inner
ball of the original local field, without global smoothness assumptions. -/
theorem weighted_stretching_integral_split_on_cylinder
    {u : VelocityField} {a b r t R : ℝ}
    (hu : ContDiffOn ℝ 1 u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r)
    {χ : Space → ℝ} (hχc : Continuous χ) (hχ : ∀ θ y, χ (rot θ y) = χ y) :
    let U := fun y => u (t, y)
    let v := meanVel U
    let w := fun y => U y - v y
    let Ω := curlField U
    let e := curlField v
    let ζ := curlField w
    (∫ x in closedBall (0 : Space) R, χ x ^ 2 * ⟪Ω x, fderiv ℝ U x (Ω x)⟫_ℝ) =
      (∫ x in closedBall (0 : Space) R, χ x ^ 2 * ⟪e x, fderiv ℝ v x (e x)⟫_ℝ) +
        (∫ x in closedBall (0 : Space) R, χ x ^ 2 * ⟪ζ x, fderiv ℝ v x (ζ x)⟫_ℝ) +
        ∫ x in closedBall (0 : Space) R, χ x ^ 2 * ⟪Ω x, fderiv ℝ w x (Ω x)⟫_ℝ := by
  let α := (a + t) / 2
  let β := (t + b) / 2
  have ha : a < α := by dsimp [α]; linarith [ht.1]
  have hab : α < β := by dsimp [α, β]; linarith [ht.1, ht.2]
  have hb : β < b := by dsimp [β]; linarith [ht.2]
  have hta : α ≤ t := by dsimp [α]; linarith [ht.1]
  have htb : t ≤ β := by dsimp [β]; linarith [ht.2]
  obtain ⟨O, ho, hi, _, hr, g, hg, hug⟩ :=
    CIVLocalCutoff.exists_inner_cylinder_extension 1 hu ha hab hb hR hRr
  let U := fun y => u (t, y)
  let G := fun y => g (t, y)
  let v := meanVel U
  let V := meanVel G
  let w := fun y => U y - v y
  let W := fun y => G y - V y
  have hmean : EqOn (meanVelocity u) (meanVelocity g) O := meanVelocity_eqOn hr hug
  have hjet (y : Space) (hy : y ∈ closedBall (0 : Space) R) :
      U =ᶠ[𝓝 y] G ∧ v =ᶠ[𝓝 y] V ∧ w =ᶠ[𝓝 y] W := by
    have hm : ∀ᶠ z in 𝓝 y, (t, z) ∈ O :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (ho.mem_nhds (hi ⟨⟨hta, htb⟩, hy⟩))
    have h0 : U =ᶠ[𝓝 y] G := hm.mono (fun z hz => hug hz)
    have h1 : v =ᶠ[𝓝 y] V := by
      apply hm.mono
      intro z hz
      change meanVelocity u (t, z) = meanVelocity g (t, z)
      exact hmean hz
    exact ⟨h0, h1, h0.sub h1⟩
  have h0 : (∫ y in closedBall (0 : Space) R, χ y ^ 2 *
      ⟪curlField U y, fderiv ℝ U y (curlField U y)⟫_ℝ) =
      ∫ y in closedBall (0 : Space) R, χ y ^ 2 *
        ⟪curlField G y, fderiv ℝ G y (curlField G y)⟫_ℝ := by
    apply setIntegral_congr_fun measurableSet_closedBall
    intro y hy
    dsimp only
    rw [curlField_congr_of_eventuallyEq (hjet y hy).1, (hjet y hy).1.fderiv_eq]
  have h1 : (∫ y in closedBall (0 : Space) R, χ y ^ 2 *
      ⟪curlField v y, fderiv ℝ v y (curlField v y)⟫_ℝ) =
      ∫ y in closedBall (0 : Space) R, χ y ^ 2 *
        ⟪curlField V y, fderiv ℝ V y (curlField V y)⟫_ℝ := by
    apply setIntegral_congr_fun measurableSet_closedBall
    intro y hy
    dsimp only
    rw [curlField_congr_of_eventuallyEq (hjet y hy).2.1, (hjet y hy).2.1.fderiv_eq]
  have h2 : (∫ y in closedBall (0 : Space) R, χ y ^ 2 *
      ⟪curlField w y, fderiv ℝ v y (curlField w y)⟫_ℝ) =
      ∫ y in closedBall (0 : Space) R, χ y ^ 2 *
        ⟪curlField W y, fderiv ℝ V y (curlField W y)⟫_ℝ := by
    apply setIntegral_congr_fun measurableSet_closedBall
    intro y hy
    dsimp only
    rw [curlField_congr_of_eventuallyEq (hjet y hy).2.2, (hjet y hy).2.1.fderiv_eq]
  have h3 : (∫ y in closedBall (0 : Space) R, χ y ^ 2 *
      ⟪curlField U y, fderiv ℝ w y (curlField U y)⟫_ℝ) =
      ∫ y in closedBall (0 : Space) R, χ y ^ 2 *
        ⟪curlField G y, fderiv ℝ W y (curlField G y)⟫_ℝ := by
    apply setIntegral_congr_fun measurableSet_closedBall
    intro y hy
    dsimp only
    rw [curlField_congr_of_eventuallyEq (hjet y hy).1, (hjet y hy).2.2.fderiv_eq]
  change (∫ y in closedBall (0 : Space) R, χ y ^ 2 *
    ⟪curlField U y, fderiv ℝ U y (curlField U y)⟫_ℝ) =
    (∫ y in closedBall (0 : Space) R, χ y ^ 2 *
      ⟪curlField v y, fderiv ℝ v y (curlField v y)⟫_ℝ) +
      (∫ y in closedBall (0 : Space) R, χ y ^ 2 *
        ⟪curlField w y, fderiv ℝ v y (curlField w y)⟫_ℝ) +
      ∫ y in closedBall (0 : Space) R, χ y ^ 2 *
        ⟪curlField U y, fderiv ℝ w y (curlField U y)⟫_ℝ
  rw [h0, h1, h2, h3]
  exact CIVAngularIntegral.weighted_stretching_integral_split
    (hg.comp (contDiff_const.prodMk contDiff_id)) hχc hχ R

end Mettapedia.FluidDynamics.NavierStokes.CIVLocalAngularStretching
