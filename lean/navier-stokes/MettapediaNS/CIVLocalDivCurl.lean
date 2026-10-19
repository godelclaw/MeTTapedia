import MettapediaNS.CIVSecondDivCurl
import MettapediaNS.CIVAngularSmooth

/-!
# Universal div-curl recovery for the original local fluid

The cutoff and both derivative orders belong to the original field.
Smooth extensions agree on an open physical neighbourhood and need
satisfy no equation elsewhere. The same result applies to its actual
angular vector mean. All cutoff-gradient costs remain explicit.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVLocalDivCurl

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
  (VelocityField SpaceTime coordinateVector spatialDivergence spatialDerivative)
open SwirlBudget AveragedSwirl CIVAngularMean CIVAngularEquation CIVAngularLocal CIVAngularSmooth
open CIVAngularCurl CIVAngularTensor CIVCutoffDivCurl CIVSecondDivCurl
open EulerSmoothLimit EulerMeanVectorIdentities
open scoped Topology ContDiff InnerProductSpace

private theorem curl_eventuallyEq {U V : Space → Space} {x : Space}
    (h : U =ᶠ[𝓝 x] V) : curlField U =ᶠ[𝓝 x] curlField V := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  rw [← curlLinear_fderiv, ← curlLinear_fderiv, hy]

private theorem derivativeSq_congr {U V : Space → Space} {x : Space}
    (h : U =ᶠ[𝓝 x] V) : derivativeSq U x = derivativeSq V x := by
  simp only [derivativeSq, h.fderiv_eq]

private theorem hessianSq_congr {U V : Space → Space} {x : Space}
    (h : U =ᶠ[𝓝 x] V) : hessianSq U x = hessianSq V x := by
  unfold hessianSq
  apply Finset.sum_congr rfl
  intro i _
  apply derivativeSq_congr
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  exact congrArg (fun A : Space →L[ℝ] Space => A (EuclideanSpace.single i 1)) hy

private theorem integral_mul_congr_on_support {χ W f g : Space → ℝ}
    (hW : ∀ x ∉ tsupport χ, W x = 0)
    (he : ∀ x ∈ tsupport χ, f x = g x) :
    (∫ x, W x * f x) = ∫ x, W x * g x := by
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ tsupport χ
  · rw [he x hx]
  · rw [hW x hx, zero_mul, zero_mul]

private theorem gradient_zero_outside {χ : Space → ℝ} {x : Space}
    (hx : x ∉ tsupport χ) : gradient χ x = 0 := by
  ext i
  rw [EulerMeanHarmonic.gradient_coordinate]
  unfold EulerVectorCalculus.partialDerivative
  rw [fderiv_of_notMem_tsupport ℝ hx]
  simp

/-- Both derivative orders are recovered for the SAME original local
solenoidal field, without a global evolution or exterior regularity premise. -/
theorem recovery_on_cylinder {u : VelocityField} {a b r t R : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r)
    (hdiv : ∀ x ∈ ball (0 : Space) r, spatialDivergence u t x = 0)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R) :
    let U := fun y => u (t, y)
    ((∫ x, χ x ^ 2 * derivativeSq U x) ≤
      4 * (∫ x, χ x ^ 2 * ‖curlField U x‖ ^ 2) +
        8 * ∫ x, ‖gradient χ x‖ ^ 2 * ‖U x‖ ^ 2) ∧
    ((∫ x, χ x ^ 2 * hessianSq U x) ≤
      4 * (∫ x, χ x ^ 2 * derivativeSq (curlField U) x) +
        8 * ∫ x, ‖gradient χ x‖ ^ 2 * derivativeSq U x) := by
  let α := (a + t) / 2
  let β := (t + b) / 2
  have ha : a < α := by dsimp [α]; linarith [ht.1]
  have hab : α < β := by dsimp [α, β]; linarith [ht.1, ht.2]
  have hb : β < b := by dsimp [β]; linarith [ht.2]
  have hta : α ≤ t := by dsimp [α]; linarith [ht.1]
  have htb : t ≤ β := by dsimp [β]; linarith [ht.2]
  obtain ⟨O, ho, hi, hs, _, g, hg, hug⟩ :=
    CIVLocalCutoff.exists_inner_cylinder_extension (⊤ : ℕ∞) hu ha hab hb hR hRr
  let U := fun y => u (t, y)
  let G := fun y => g (t, y)
  let B : Set Space := {x | (t, x) ∈ O}
  have hB : IsOpen B := ho.preimage (continuous_const.prodMk continuous_id)
  have hχB : tsupport χ ⊆ B := fun x hx => hi ⟨⟨hta, htb⟩, hsχ hx⟩
  have hjet (x : Space) (hx : x ∈ B) : U =ᶠ[𝓝 x] G := by
    have hm : ∀ᶠ y in 𝓝 x, (t, y) ∈ O :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (ho.mem_nhds hx)
    exact hm.mono (fun y hy => hug hy)
  have hG : ContDiff ℝ ∞ G := hg.comp (contDiff_const.prodMk contDiff_id)
  have hdG (x : Space) (hx : x ∈ B) : divergence G x = 0 := by
    rw [divergence_eq_coordinate_sum, ← (hjet x hx).fderiv_eq]
    simpa only [spatialDivergence, spatialDerivative, coordinateVector, U] using
      hdiv x (hs hx).2
  have hcχ : HasCompactSupport χ :=
    (isCompact_closedBall (0 : Space) R).of_isClosed_subset (isClosed_tsupport _) hsχ
  have hzero (x : Space) (hx : x ∉ tsupport χ) : χ x ^ 2 = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hx]
    norm_num
  have hgradzero (x : Space) (hx : x ∉ tsupport χ) : ‖gradient χ x‖ ^ 2 = 0 := by
    rw [gradient_zero_outside hx, norm_zero, zero_pow (by norm_num)]
  have hval (x : Space) (hx : x ∈ tsupport χ) : U x = G x :=
    (hjet x (hχB hx)).eq_of_nhds
  have hD (x : Space) (hx : x ∈ tsupport χ) : derivativeSq U x = derivativeSq G x :=
    derivativeSq_congr (hjet x (hχB hx))
  have hC (x : Space) (hx : x ∈ tsupport χ) : curlField U x = curlField G x :=
    (curl_eventuallyEq (hjet x (hχB hx))).eq_of_nhds
  have h0 := integral_mul_congr_on_support hzero hD
  have h1 := integral_mul_congr_on_support hzero (fun x hx => congrArg (fun v : Space => ‖v‖ ^ 2) (hC x hx))
  have h2 := integral_mul_congr_on_support hgradzero (fun x hx => congrArg (fun v : Space => ‖v‖ ^ 2) (hval x hx))
  have h3 := integral_mul_congr_on_support hzero
    (fun x hx => hessianSq_congr (hjet x (hχB hx)))
  have h4 := integral_mul_congr_on_support hzero
    (fun x hx => derivativeSq_congr (curl_eventuallyEq (hjet x (hχB hx))))
  have h5 := integral_mul_congr_on_support hgradzero hD
  change ((∫ x, χ x ^ 2 * derivativeSq U x) ≤ _) ∧
    ((∫ x, χ x ^ 2 * hessianSq U x) ≤ _)
  rw [h0, h1, h2, h3, h4, h5]
  exact ⟨weighted_derivativeSq_le χ G hχ hcχ hG (fun x hx => hdG x (hχB hx)),
    weighted_hessianSq_le χ G hχ hcχ hG hB hχB hdG⟩

/-- The two universal-principal estimates concern the original fluid's
OWN angular vector mean, not an independently supplied axisymmetric field. -/
theorem mean_recovery_on_cylinder {u : VelocityField} {a b r t R : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r)
    (hdiv : ∀ x ∈ ball (0 : Space) r, spatialDivergence u t x = 0)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsχ : tsupport χ ⊆ closedBall (0 : Space) R) :
    let V := meanVel (fun y => u (t, y))
    ((∫ x, χ x ^ 2 * derivativeSq V x) ≤
      4 * (∫ x, χ x ^ 2 * ‖curlField V x‖ ^ 2) +
        8 * ∫ x, ‖gradient χ x‖ ^ 2 * ‖V x‖ ^ 2) ∧
    ((∫ x, χ x ^ 2 * hessianSq V x) ≤
      4 * (∫ x, χ x ^ 2 * derivativeSq (curlField V) x) +
        8 * ∫ x, ‖gradient χ x‖ ^ 2 * derivativeSq V x) := by
  apply recovery_on_cylinder (u := meanVelocity u)
    (meanVelocity_contDiffOn_cylinder hu) ht hR hRr
  · intro x hx
    exact mean_incompressible_on_cylinder (hu.of_le (by simp)) ht
      (mem_ball_zero_iff.mp hx) hdiv
  · exact hχ
  · exact hsχ

end Mettapedia.FluidDynamics.NavierStokes.CIVLocalDivCurl
