import MettapediaNS.CIVMeanRotationObservations
import MettapediaNS.CIVMeanMeridionalSize

/-!
# Mean stretching at every physical point, including the axis

The signed meridian law is transported along the actual rotation
orbits. The axis is treated directly: horizontal vorticity vanishes
there, leaving axial stretching paid by the same physical observer.
No profile-plane measure replaces physical three-dimensional volume.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVMeanPointwise

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement (VelocityField SpaceTime)
open SwirlBudget AveragedSwirl CIVAngularMean CIVAngularEquation CIVAngularSmooth CIVAngularCurl
open CIVAngularTensor CIVWeightedAngularTensor CIVAxisStretchingBound CIVMeanMeridionalSize
open CIVAxialCurl CIVMixedSwirlPairing CIVMixedStretchingIBP CIVMeridionalReflection
open CIVMeanRotationObservations CIVRecedingPhysicalObservers
open EulerSmoothLimit EulerMeanVectorIdentities
open scoped Topology ContDiff InnerProductSpace

private theorem curl_germ {V E : Space → Space} {x : Space}
    (h : V =ᶠ[𝓝 x] E) : curlField V =ᶠ[𝓝 x] curlField E := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  rw [← curlLinear_fderiv, ← curlLinear_fderiv, hy]

private theorem derivativeSq_germ {V E : Space → Space} {x : Space}
    (h : V =ᶠ[𝓝 x] E) : derivativeSq V x = derivativeSq E x := by
  simp only [derivativeSq, h.fderiv_eq]

private theorem component_sq_le (v : Space) (i : Fin 3) : (v i) ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)

/-- The actual stretching and mixed observation at the axis. This
avoids radial division and needs no deletion of an exceptional set. -/
theorem axis_observations (V : Space → Space) (hV : ContDiff ℝ ∞ V)
    (hrot : ∀ θ x, V (rot θ x) = rot θ (V x)) (Z : ℝ) :
    let x : Space := !₂[0, 0, Z]
    let Ω := curlField V x
    ⟪Ω, fderiv ℝ V x Ω⟫_ℝ = (fderiv ℝ V x (e 2)) 2 * ‖Ω‖ ^ 2 ∧
      Ω 2 * ⟪vectorPartial V 2 x, axialCurl V x⟫_ℝ = 0 := by
  let x : Space := !₂[0, 0, Z]
  let Ω := curlField V x
  have hC := CIVWeightedCurlIBP.curlField_smooth hV
  have hh := horizontal_bound_on_meridian (curlField V) 0 Z
    (hC.differentiable (by simp) x)
    (fun θ => curl_equivariant (hV.differentiable (by simp)) hrot θ x)
  change (Ω 0) ^ 2 + (Ω 1) ^ 2 ≤ 0 ^ 2 * derivativeSq (curlField V) x at hh
  norm_num only [zero_pow, zero_mul] at hh
  have h0 : Ω 0 = 0 := (sq_eq_zero_iff).mp (by nlinarith [sq_nonneg (Ω 0), sq_nonneg (Ω 1)])
  have h1 : Ω 1 = 0 := (sq_eq_zero_iff).mp (by nlinarith [sq_nonneg (Ω 0), sq_nonneg (Ω 1)])
  have he : Ω = Ω 2 • e 2 := by
    ext i
    fin_cases i <;> simp [e_apply, h0, h1]
  have hn : ‖Ω‖ ^ 2 = (Ω 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [h0, h1]
  constructor
  · change ⟪Ω, fderiv ℝ V x Ω⟫_ℝ = _
    rw [hn]
    conv_lhs => rw [he, map_smul]
    simp [PiLp.inner_apply, PiLp.smul_apply, e_apply]
    ring
  · have hm := mixed_point_on_meridian V hV hrot 0 Z
    dsimp only at hm ⊢
    rw [hm]
    change (fderiv ℝ V x (e 0)) 2 * Ω 0 * Ω 2 = 0
    rw [h0]
    ring

/-- The original local angular mean obeys the signed bound everywhere
in the inner ball. The meridional observer and swirl amplitude are the
original ones; the extension satisfies no exterior fluid equation. -/
theorem pointwise_on_cylinder {u : VelocityField} {a b r t R G m p : ℝ}
    (hu : ContDiffOn ℝ ∞ u (CIVLocalCutoff.cylinder a b r))
    (ht : t ∈ Ioo a b) (hR : 0 < R) (hRr : R < r)
    (hG : ∀ ρ Z : ℝ, 0 ≤ ρ → ‖!₂[ρ, 0, Z]‖ ≤ R →
      physicalMeridionalSize (meanVelocity u) (t, (ρ, Z)) ≤ G)
    (hm : 0 ≤ m) (hp : 0 < p) {x : Space} (hx : x ∈ closedBall (0 : Space) R)
    (hw : ‖swirl (meanVel (fun y => u (t, y))) x‖ ≤ m) :
    let V := meanVel (fun y => u (t, y))
    let Ω := curlField V x
    ⟪Ω, fderiv ℝ V x Ω⟫_ℝ ≤ p * derivativeSq (curlField V) x +
      (G + m ^ 2 / p) * ‖Ω‖ ^ 2 + Ω 2 * ⟪vectorPartial V 2 x, axialCurl V x⟫_ℝ := by
  let V := meanVel (fun y => u (t, y))
  obtain ⟨O, ho, hi, _, E, hE, hrot, hVE, hSE⟩ :=
    CIVLocalMixedStretching.exists_extension hu ht hR hRr
  have hj (y : Space) (hy : y ∈ closedBall (0 : Space) R) : V =ᶠ[𝓝 y] E :=
    Filter.mem_of_superset (ho.mem_nhds (hi hy)) (fun _ h => hVE h)
  obtain ⟨ρ, θ, hρ, hxy⟩ := exists_meridian_orbit x
  let y : Space := !₂[ρ, 0, x 2]
  have hxy' : x = rot θ y := hxy
  have hy : y ∈ closedBall (0 : Space) R := by
    rw [mem_closedBall_zero_iff] at hx ⊢
    rwa [hxy', norm_rot] at hx
  have hynorm : ‖y‖ < r := (mem_closedBall_zero_iff.mp hy).trans_lt hRr
  have hcx := curl_germ (hj x hx)
  have hcy := curl_germ (hj y hy)
  have hsw : ‖swirl E y‖ ≤ m := by
    have he : ‖swirl E x‖ ≤ m := by rw [← hSE (hi hx)]; exact hw
    rw [hxy', swirl_equivariant hrot, norm_rot] at he
    exact he
  have hs1 : (swirl E y) 1 = (E y) 1 := by
    have hr : reflect y = y := by ext i; fin_cases i <;> simp [y, reflect]
    change ((1 / 2 : ℝ) • (E y - reflect (E (reflect y)))) 1 = (E y) 1
    rw [hr]
    simp [reflect, PiLp.smul_apply, PiLp.sub_apply]
    ring
  have hmEy : ((E y) 1) ^ 2 ≤ m ^ 2 := by
    have hh := component_sq_le (swirl E y) 1
    rw [hs1] at hh
    exact hh.trans ((sq_le_sq₀ (norm_nonneg _) hm).2 hsw)
  have hEy : ⟪curlField E y, fderiv ℝ E y (curlField E y)⟫_ℝ ≤
      p * derivativeSq (curlField E) y + (G + m ^ 2 / p) * ‖curlField E y‖ ^ 2 +
        (curlField E y) 2 * ⟪vectorPartial E 2 y, axialCurl E y⟫_ℝ := by
    by_cases hρ0 : ρ = 0
    · have ha := axis_observations E hE hrot (x 2)
      have ha' : ⟪curlField E y, fderiv ℝ E y (curlField E y)⟫_ℝ =
        (fderiv ℝ E y (e 2)) 2 * ‖curlField E y‖ ^ 2 ∧
        (curlField E y) 2 * ⟪vectorPartial E 2 y, axialCurl E y⟫_ℝ = 0 := by
          simpa only [y, hρ0] using ha
      have hb := axial_derivative_le_size_on_cylinder (meanVelocity_contDiffOn_cylinder hu) ht hynorm
      simp only [meanVelocity] at hb
      rw [(hj y hy).fderiv_eq] at hb
      have hcoef := (le_abs_self ((fderiv ℝ E y (e 2)) 2)).trans
        (hb.trans (hG ρ (x 2) hρ (mem_closedBall_zero_iff.mp hy)))
      have hh := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖curlField E y‖)
      rw [ha'.1, ha'.2]
      nlinarith [derivativeSq_nonneg (curlField E) y,
        mul_nonneg (div_nonneg (sq_nonneg m) hp.le) (sq_nonneg ‖curlField E y‖)]
    · have hρpos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
      have hh := actual_mean_signed_stretching_of_size hu ht hρpos hynorm hp
      change ⟪curlField V y, fderiv ℝ V y (curlField V y)⟫_ℝ ≤
        p * derivativeSq (curlField V) y +
          (physicalMeridionalSize (meanVelocity u) (t, (ρ, x 2)) + ((V y) 1) ^ 2 / p) *
            ‖curlField V y‖ ^ 2 +
          (fderiv ℝ V y (e 0)) 2 * (curlField V y) 0 * (curlField V y) 2 at hh
      rw [(hj y hy).fderiv_eq, hcy.eq_of_nhds, derivativeSq_germ hcy, (hj y hy).eq_of_nhds] at hh
      have hcoef := add_le_add (hG ρ (x 2) hρ (mem_closedBall_zero_iff.mp hy))
        (div_le_div_of_nonneg_right hmEy hp.le)
      have hcost := mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖curlField E y‖)
      have hmix := mixed_point_on_meridian E hE hrot ρ (x 2)
      dsimp only at hmix
      rw [hmix]
      linarith
  have hC := CIVWeightedCurlIBP.curlField_smooth hE
  change ⟪curlField V x, fderiv ℝ V x (curlField V x)⟫_ℝ ≤
    p * derivativeSq (curlField V) x + (G + m ^ 2 / p) * ‖curlField V x‖ ^ 2 +
      (curlField V x) 2 * ⟪vectorPartial V 2 x, axialCurl V x⟫_ℝ
  simp only [hcx.eq_of_nhds, (hj x hx).fderiv_eq, derivativeSq_germ hcx, vectorPartial, axialCurl]
  change ⟪curlField E x, fderiv ℝ E x (curlField E x)⟫_ℝ ≤
    p * derivativeSq (curlField E) x + (G + m ^ 2 / p) * ‖curlField E x‖ ^ 2 +
      (curlField E x) 2 * ⟪vectorPartial E 2 x, axialCurl E x⟫_ℝ
  rw [hxy', stretching_equivariant (hE.differentiable (by simp)) hrot,
    derivativeSq_equivariant (hC.differentiable (by simp))
      (curl_equivariant (hE.differentiable (by simp)) hrot),
    mixed_point_equivariant (hE.differentiable (by simp)) hrot,
    curl_equivariant (hE.differentiable (by simp)) hrot, norm_rot]
  exact hEy

end Mettapedia.FluidDynamics.NavierStokes.CIVMeanPointwise
