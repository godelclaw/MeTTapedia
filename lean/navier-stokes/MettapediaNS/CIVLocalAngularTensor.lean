import MettapediaNS.CIVWeightedAngularTensor
import MettapediaNS.CIVAngularLocal

/-!
# The original local fluid's weighted vorticity-gradient contractions

The derivative energy belongs to the original velocity, its own angular
mean and its genuine fluctuation. Local extensions preserve both levels
of spatial derivatives on a neighbourhood of the whole physical ball.
No global NS evolution or terminal regularity is imposed on an extension.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVLocalAngularTensor

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open SwirlBudget AveragedSwirl CIVAngularMean CIVAngularEquation CIVAngularLocal
open CIVAngularCurl CIVAngularTensor CIVWeightedAngularTensor
open scoped Topology ContDiff

private theorem curl_eventuallyEq {U V : Space → Space} {x : Space} (h : U =ᶠ[𝓝 x] V) :
    curlField U =ᶠ[𝓝 x] curlField V := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  rw [← curlLinear_fderiv, ← curlLinear_fderiv, hy]

private theorem derivativeSq_congr {U V : Space → Space} {x : Space}
    (h : U =ᶠ[𝓝 x] V) : derivativeSq U x = derivativeSq V x := by
  simp only [derivativeSq, h.fderiv_eq]

/-- The actual local mean and fluctuation vorticity gradients each
contract the original weighted Frobenius energy, with coefficient one. -/
theorem vorticityGradient_contractions_on_cylinder
    {u : VelocityField} {a b r t R : ℝ}
    (hu : ContDiffOn ℝ 2 u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r)
    {χ : Space → ℝ} (hχc : Continuous χ) (hχ : ∀ θ y, χ (rot θ y) = χ y) :
    let U := fun y => u (t, y)
    (∫ x in closedBall (0 : Space) R,
      χ x ^ 2 * derivativeSq (curlField (meanVel U)) x) ≤
      (∫ x in closedBall (0 : Space) R, χ x ^ 2 * derivativeSq (curlField U) x) ∧
      (∫ x in closedBall (0 : Space) R,
        χ x ^ 2 * derivativeSq (curlField (fun y => U y - meanVel U y)) x) ≤
        ∫ x in closedBall (0 : Space) R, χ x ^ 2 * derivativeSq (curlField U) x := by
  let α := (a + t) / 2
  let β := (t + b) / 2
  have ha : a < α := by dsimp [α]; linarith [ht.1]
  have hab : α < β := by dsimp [α, β]; linarith [ht.1, ht.2]
  have hb : β < b := by dsimp [β]; linarith [ht.2]
  have hta : α ≤ t := by dsimp [α]; linarith [ht.1]
  have htb : t ≤ β := by dsimp [β]; linarith [ht.2]
  obtain ⟨O, ho, hi, _, hr, g, hg, hug⟩ :=
    CIVLocalCutoff.exists_inner_cylinder_extension 2 hu ha hab hb hR hRr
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
  have h0 : (∫ y in closedBall (0 : Space) R, χ y ^ 2 * derivativeSq (curlField U) y) =
      ∫ y in closedBall (0 : Space) R, χ y ^ 2 * derivativeSq (curlField G) y := by
    apply setIntegral_congr_fun measurableSet_closedBall
    intro y hy
    dsimp only
    rw [derivativeSq_congr (curl_eventuallyEq (hjet y hy).1)]
  have h1 : (∫ y in closedBall (0 : Space) R, χ y ^ 2 * derivativeSq (curlField v) y) =
      ∫ y in closedBall (0 : Space) R, χ y ^ 2 * derivativeSq (curlField V) y := by
    apply setIntegral_congr_fun measurableSet_closedBall
    intro y hy
    dsimp only
    rw [derivativeSq_congr (curl_eventuallyEq (hjet y hy).2.1)]
  have h2 : (∫ y in closedBall (0 : Space) R, χ y ^ 2 * derivativeSq (curlField w) y) =
      ∫ y in closedBall (0 : Space) R, χ y ^ 2 * derivativeSq (curlField W) y := by
    apply setIntegral_congr_fun measurableSet_closedBall
    intro y hy
    dsimp only
    rw [derivativeSq_congr (curl_eventuallyEq (hjet y hy).2.2)]
  change (∫ y in closedBall (0 : Space) R, χ y ^ 2 * derivativeSq (curlField v) y) ≤
    (∫ y in closedBall (0 : Space) R, χ y ^ 2 * derivativeSq (curlField U) y) ∧
    (∫ y in closedBall (0 : Space) R, χ y ^ 2 * derivativeSq (curlField w) y) ≤
    ∫ y in closedBall (0 : Space) R, χ y ^ 2 * derivativeSq (curlField U) y
  rw [h0, h1, h2]
  exact weighted_vorticityGradient_contractions
    (hg.comp (contDiff_const.prodMk contDiff_id)) hχc hχ R

end Mettapedia.FluidDynamics.NavierStokes.CIVLocalAngularTensor
