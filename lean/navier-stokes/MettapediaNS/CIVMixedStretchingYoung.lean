import MettapediaNS.CIVMixedStretchingIBP

/-!
# Universal payment of the signed mixed stretching integral

The absolute value is taken after the actual spatial integration by
parts. The two true receiver derivatives are bounded by the original
velocity Hessian and vorticity gradient. Cutoff work stays explicit.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVMixedStretchingYoung

open Set Filter Function MeasureTheory
open SwirlBudget CIVAngularTensor CIVWeightedAngularTensor CIVSecondDivCurl
open CIVAxialCurl CIVMeridionalReflection CIVMixedStretchingIBP CIVCutoffDivCurl
open CIVLocalQuadraticBound CIVQuadraticIntegralBound
open EulerSmoothLimit EulerMeanVectorIdentities
open scoped Topology ContDiff InnerProductSpace

private theorem component_sq_le (v : Space) (i : Fin 3) : (v i) ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)

private theorem partial_sq_le (F : Space → Space) (x : Space) (i : Fin 3) :
    ‖vectorPartial F i x‖ ^ 2 ≤ derivativeSq F x :=
  Finset.single_le_sum (fun j _ => sq_nonneg ‖fderiv ℝ F x (SwirlBudget.e j)‖) (Finset.mem_univ i)

private theorem pair_square {a X Y : ℝ} (C B : Space) (hX : 0 ≤ X)
    (ha : a ^ 2 ≤ X) (hB : ‖B‖ ^ 2 ≤ Y) :
    |a * ⟪C, B⟫_ℝ| ^ 2 ≤ ‖C‖ ^ 2 * X * Y := by
  have hi : ⟪C, B⟫_ℝ ^ 2 ≤ ‖C‖ ^ 2 * ‖B‖ ^ 2 := by
    have hh := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
      (abs_real_inner_le_norm C B)
    simpa only [sq_abs, mul_pow] using hh
  have hp := mul_le_mul ha hB (sq_nonneg ‖B‖) hX
  calc
    _ = a ^ 2 * ⟪C, B⟫_ℝ ^ 2 := by rw [sq_abs, mul_pow]
    _ ≤ a ^ 2 * (‖C‖ ^ 2 * ‖B‖ ^ 2) := mul_le_mul_of_nonneg_left hi (sq_nonneg a)
    _ = ‖C‖ ^ 2 * (a ^ 2 * ‖B‖ ^ 2) := by ring
    _ ≤ ‖C‖ ^ 2 * (X * Y) := mul_le_mul_of_nonneg_left hp (sq_nonneg ‖C‖)
    _ = _ := by ring

private theorem young {T X Y c p : ℝ} (hT : 0 ≤ T) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hc : 0 ≤ c) (hp : 0 < p) (h : T ^ 2 ≤ c * X * Y) :
    T ≤ p * X + c / (4 * p) * Y := by
  have hR : 0 ≤ p * X + c / (4 * p) * Y := by positivity
  have he : 4 * (p * X) * (c / (4 * p) * Y) = c * X * Y := by field_simp
  apply (sq_le_sq₀ hT hR).1
  nlinarith [sq_nonneg (p * X - c / (4 * p) * Y)]

/-- Pointwise payment of both actual bulk derivatives from the same
field and its own swirl, with a universal coefficient. -/
theorem mixedBulk_young (V : Space → Space) (hV : ContDiff ℝ ∞ V) (x : Space)
    {p : ℝ} (hp : 0 < p) :
    |mixedBulk V x| ≤ p * (hessianSq V x + derivativeSq (curlField V) x) +
      ‖swirl V x‖ ^ 2 / (4 * p) * (‖curlField V x‖ ^ 2 + derivativeSq V x) := by
  have hH : 0 ≤ hessianSq V x :=
    Finset.sum_nonneg (fun i _ => derivativeSq_nonneg (vectorPartial V i) x)
  have hM := derivativeSq_nonneg (curlField V) x
  have hY := sq_nonneg ‖curlField V x‖
  have hD := derivativeSq_nonneg V x
  have h0 := pair_square (swirl V x) (vectorPartial (axialCurl V) 2 x) hY
    (component_sq_le (curlField V x) 2) (norm_vectorPartial_axialCurl_sq_le V hV 2 x)
  have h0' : |(curlField V x) 2 * ⟪swirl V x, vectorPartial (axialCurl V) 2 x⟫_ℝ| ^ 2 ≤
      ‖swirl V x‖ ^ 2 * hessianSq V x * ‖curlField V x‖ ^ 2 := by nlinarith
  have h1 := pair_square (swirl V x) (axialCurl V x) hM
    ((component_sq_le (vectorPartial (curlField V) 2 x) 2).trans (partial_sq_le _ _ _))
    (norm_axialCurl_sq_le V x)
  have hy0 := young (abs_nonneg _) hH hY (sq_nonneg _) hp h0'
  have hy1 := young (abs_nonneg _) hM hD (sq_nonneg _) hp h1
  have hh := (abs_add_le _ _).trans (add_le_add hy0 hy1)
  change |(curlField V x) 2 * ⟪swirl V x, vectorPartial (axialCurl V) 2 x⟫_ℝ +
    (vectorPartial (curlField V) 2 x) 2 * ⟪swirl V x, axialCurl V x⟫_ℝ| ≤ _
  nlinarith

/-- The signed mixed integral is paid before its absolute value is
bounded. There is no bound of an integral of pointwise absolute mixed
stretching by its signed integral. -/
theorem mixed_stretching_young (χ : Space → ℝ) (V : Space → Space)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hV : ContDiff ℝ ∞ V)
    (hrot : ∀ θ x, V (SwirlBudget.rot θ x) = SwirlBudget.rot θ (V x))
    {m p : ℝ} (hm : 0 ≤ m) (hp : 0 < p)
    (hw : ∀ x ∈ tsupport χ, ‖swirl V x‖ ≤ m) :
    |mixedStretching χ V| ≤ p * (∫ x, χ x ^ 2 * hessianSq V x) +
      p * vorticityGradientEnergy χ V +
      m ^ 2 / (4 * p) * (vorticityEnergy χ V + ∫ x, χ x ^ 2 * derivativeSq V x) +
      2 * |mixedBoundary χ V| := by
  let c := m ^ 2 / (4 * p)
  have hC := CIVWeightedCurlIBP.curlField_smooth hV
  have hHi : Integrable (fun x => χ x ^ 2 * hessianSq V x) :=
    weighted_integrable hχ.continuous hc (continuous_hessianSq hV)
  have hMi : Integrable (fun x => χ x ^ 2 * derivativeSq (curlField V) x) :=
    weighted_integrable hχ.continuous hc (continuous_derivativeSq (hC.of_le (by simp)))
  have hYi : Integrable (fun x => χ x ^ 2 * ‖curlField V x‖ ^ 2) :=
    weighted_integrable hχ.continuous hc (hC.continuous.norm.pow 2)
  have hDi : Integrable (fun x => χ x ^ 2 * derivativeSq V x) :=
    weighted_integrable hχ.continuous hc (continuous_derivativeSq (hV.of_le (by simp)))
  have hAbs : Integrable (fun x => χ x ^ 2 * |mixedBulk V x|) :=
    weighted_integrable hχ.continuous hc (mixedBulk_smooth hV).continuous.abs
  have hbound : Integrable (fun x => p * (χ x ^ 2 * hessianSq V x) +
      p * (χ x ^ 2 * derivativeSq (curlField V) x) +
      c * (χ x ^ 2 * ‖curlField V x‖ ^ 2 + χ x ^ 2 * derivativeSq V x)) :=
    ((hHi.const_mul p).add (hMi.const_mul p)).add ((hYi.add hDi).const_mul c)
  have hpoint (x : Space) : χ x ^ 2 * |mixedBulk V x| ≤
      p * (χ x ^ 2 * hessianSq V x) + p * (χ x ^ 2 * derivativeSq (curlField V) x) +
      c * (χ x ^ 2 * ‖curlField V x‖ ^ 2 + χ x ^ 2 * derivativeSq V x) := by
    by_cases hx : x ∈ tsupport χ
    · have hs := (sq_le_sq₀ (norm_nonneg _) hm).2 (hw x hx)
      have hc0 := div_le_div_of_nonneg_right hs (show 0 ≤ 4 * p by positivity)
      have ht := mul_le_mul_of_nonneg_right hc0
        (add_nonneg (sq_nonneg ‖curlField V x‖) (derivativeSq_nonneg V x))
      have hh := (mixedBulk_young V hV x hp).trans (add_le_add le_rfl ht)
      have hχb := mul_le_mul_of_nonneg_left hh (sq_nonneg (χ x))
      convert! hχb using 1
      dsimp [c]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp
  have hI : |∫ x, χ x ^ 2 * mixedBulk V x| ≤
      p * (∫ x, χ x ^ 2 * hessianSq V x) + p * vorticityGradientEnergy χ V +
      c * (vorticityEnergy χ V + ∫ x, χ x ^ 2 * derivativeSq V x) := by
    calc
      _ ≤ ∫ x, |χ x ^ 2 * mixedBulk V x| := abs_integral_le_integral_abs
      _ = ∫ x, χ x ^ 2 * |mixedBulk V x| := by simp only [abs_mul, abs_sq]
      _ ≤ ∫ x, (p * (χ x ^ 2 * hessianSq V x) +
          p * (χ x ^ 2 * derivativeSq (curlField V) x) +
          c * (χ x ^ 2 * ‖curlField V x‖ ^ 2 + χ x ^ 2 * derivativeSq V x)) :=
        integral_mono hAbs hbound hpoint
      _ = _ := by
        have h0 := integral_add (hHi.const_mul p) (hMi.const_mul p)
        have h1 := integral_add ((hHi.const_mul p).add (hMi.const_mul p)) ((hYi.add hDi).const_mul c)
        have h2 := integral_add hYi hDi
        simp only [Pi.add_apply] at h0 h1 h2
        rw [h1, h0, integral_const_mul, integral_const_mul, integral_const_mul, h2]
        rfl
  rw [mixed_stretching_ibp χ V hχ hc hV hrot]
  have hh := abs_sub (-(∫ x, χ x ^ 2 * mixedBulk V x)) (2 * mixedBoundary χ V)
  rw [abs_neg, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at hh
  exact hh.trans (add_le_add hI le_rfl)

/-- Universal principal vorticity coefficients after actual div-curl
recovery. Every cutoff remainder and its signed boundary work remain. -/
theorem mixed_stretching_le_vorticity (χ : Space → ℝ) (V : Space → Space)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hV : ContDiff ℝ ∞ V)
    (hrot : ∀ θ x, V (SwirlBudget.rot θ x) = SwirlBudget.rot θ (V x))
    {O : Set Space} (hO : IsOpen O) (hχO : tsupport χ ⊆ O)
    (hdiv : ∀ x ∈ O, divergence V x = 0)
    {m α : ℝ} (hm : 0 ≤ m) (hα : 0 < α)
    (hw : ∀ x ∈ tsupport χ, ‖swirl V x‖ ≤ m) :
    |mixedStretching χ V| ≤ α * vorticityGradientEnergy χ V +
      (25 / (4 * α)) * m ^ 2 * vorticityEnergy χ V +
      (10 / α) * m ^ 2 * cutoffVelocityEnergy χ V +
      (8 * α / 5) * cutoffDerivativeEnergy χ V + 2 * |mixedBoundary χ V| := by
  have hp : 0 < α / 5 := by positivity
  let H := ∫ x, χ x ^ 2 * hessianSq V x
  let D := ∫ x, χ x ^ 2 * derivativeSq V x
  let Y := vorticityEnergy χ V
  let M := vorticityGradientEnergy χ V
  let R0 := cutoffVelocityEnergy χ V
  let R1 := cutoffDerivativeEnergy χ V
  let c := m ^ 2 / (4 * (α / 5))
  have hh : |mixedStretching χ V| ≤ (α / 5) * H + (α / 5) * M + c * (Y + D) +
      2 * |mixedBoundary χ V| := mixed_stretching_young χ V hχ hc hV hrot hm hp hw
  have hD : D ≤ 4 * Y + 8 * R0 :=
    weighted_derivativeSq_le χ V hχ hc hV (fun x hx => hdiv x (hχO hx))
  have hH : H ≤ 4 * M + 8 * R1 := weighted_hessianSq_le χ V hχ hc hV hO hχO hdiv
  have hH' := mul_le_mul_of_nonneg_left hH hp.le
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hD' := mul_le_mul_of_nonneg_left hD hc0
  change |mixedStretching χ V| ≤ α * M + (25 / (4 * α)) * m ^ 2 * Y +
    (10 / α) * m ^ 2 * R0 + (8 * α / 5) * R1 + 2 * |mixedBoundary χ V|
  calc
    _ ≤ (α / 5) * (4 * M + 8 * R1) + (α / 5) * M +
        c * (Y + (4 * Y + 8 * R0)) + 2 * |mixedBoundary χ V| := by nlinarith
    _ = _ := by dsimp [c]; field_simp [hα.ne']; ring

end Mettapedia.FluidDynamics.NavierStokes.CIVMixedStretchingYoung
