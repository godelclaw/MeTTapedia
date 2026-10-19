import MettapediaNS.CIVQuadraticReceiverBound

/-!
# Integrated quadratic stretching with universal principal coefficients

The fluctuation amplitude is bounded only on the cutoff support.
The entire cutoff contribution stays in the conclusion. Its uniform
terminal price is a separate full-fluid annulus obligation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVQuadraticIntegralBound

open Set Filter MeasureTheory
open SwirlBudget CIVAngularTensor CIVWeightedAngularTensor CIVSecondDivCurl
open CIVCutoffDivCurl CIVWeightedCurlIBP CIVQuadraticReceiverBound
open EulerSmoothLimit EulerMeanVectorIdentities EulerPacketCrossProduct
open scoped Topology ContDiff InnerProductSpace

theorem continuous_hessianSq {V : Space → Space} (hV : ContDiff ℝ ∞ V) :
    Continuous (hessianSq V) := by
  apply continuous_finsetSum
  intro i _
  exact continuous_derivativeSq ((vectorPartial_smooth V hV i).of_le (by simp))

/-- The quadratic fluctuation term is paid by genuine Hessian/vorticity
energies and its exact boundary contribution, with universal coefficients. -/
theorem quadratic_stretching_young (χ : Space → ℝ) (V W : Space → Space)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    {m p : ℝ} (hm : 0 ≤ m) (hp : 0 < p)
    (hw : ∀ x ∈ tsupport χ, ‖W x‖ ≤ m) :
    |∫ x, χ x ^ 2 * ⟪curlField W x, fderiv ℝ V x (curlField W x)⟫_ℝ| ≤
      p * (∫ x, χ x ^ 2 * hessianSq V x) +
        p * (∫ x, χ x ^ 2 * derivativeSq (curlField W) x) +
        (18 / p) * m ^ 2 * ((∫ x, χ x ^ 2 * ‖curlField W x‖ ^ 2) +
          ∫ x, χ x ^ 2 * derivativeSq V x) +
        2 * |∫ x, χ x * ⟪W x, cross (gradient χ x) (quadraticReceiver V W x)⟫_ℝ| := by
  let c := (18 / p) * m ^ 2
  have hz := curlField_smooth hW
  have hA := quadraticReceiver_smooth hV hW
  have hHi : Integrable (fun x => χ x ^ 2 * hessianSq V x) :=
    weighted_integrable hχ.continuous hc (continuous_hessianSq hV)
  have hZi : Integrable (fun x => χ x ^ 2 * derivativeSq (curlField W) x) :=
    weighted_integrable hχ.continuous hc (continuous_derivativeSq (hz.of_le (by simp)))
  have hYi : Integrable (fun x => χ x ^ 2 * ‖curlField W x‖ ^ 2) :=
    weighted_integrable hχ.continuous hc (hz.continuous.norm.pow 2)
  have hGi : Integrable (fun x => χ x ^ 2 * derivativeSq V x) :=
    weighted_integrable hχ.continuous hc (continuous_derivativeSq (hV.of_le (by simp)))
  have hAbs : Integrable (fun x => χ x ^ 2 * |⟪W x, curlField (quadraticReceiver V W) x⟫_ℝ|) :=
    weighted_integrable hχ.continuous hc
      (hW.continuous.inner (curlField_smooth hA).continuous).abs
  have hbound : Integrable (fun x => p * (χ x ^ 2 * hessianSq V x) +
      p * (χ x ^ 2 * derivativeSq (curlField W) x) +
      c * (χ x ^ 2 * ‖curlField W x‖ ^ 2 + χ x ^ 2 * derivativeSq V x)) :=
    ((hHi.const_mul p).add (hZi.const_mul p)).add ((hYi.add hGi).const_mul c)
  have hpoint (x : Space) : χ x ^ 2 * |⟪W x, curlField (quadraticReceiver V W) x⟫_ℝ| ≤
      p * (χ x ^ 2 * hessianSq V x) + p * (χ x ^ 2 * derivativeSq (curlField W) x) +
        c * (χ x ^ 2 * ‖curlField W x‖ ^ 2 + χ x ^ 2 * derivativeSq V x) := by
    by_cases hx : x ∈ tsupport χ
    · have hs := (sq_le_sq₀ (norm_nonneg _) hm).2 (hw x hx)
      have hcoef : 0 ≤ 18 / p := by positivity
      have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hcoef)
        (add_nonneg (sq_nonneg ‖curlField W x‖) (derivativeSq_nonneg V x))
      have hh := (receiver_inner_young V W hV hW x hp).trans (add_le_add (le_refl _) ht)
      have hhχ := mul_le_mul_of_nonneg_left hh (sq_nonneg (χ x))
      convert! hhχ using 1
      dsimp [c]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp
  have hJ : |∫ x, χ x ^ 2 * ⟪W x, curlField (quadraticReceiver V W) x⟫_ℝ| ≤
      p * (∫ x, χ x ^ 2 * hessianSq V x) +
        p * (∫ x, χ x ^ 2 * derivativeSq (curlField W) x) +
        c * ((∫ x, χ x ^ 2 * ‖curlField W x‖ ^ 2) + ∫ x, χ x ^ 2 * derivativeSq V x) := by
    calc
      _ ≤ ∫ x, |χ x ^ 2 * ⟪W x, curlField (quadraticReceiver V W) x⟫_ℝ| :=
        abs_integral_le_integral_abs
      _ = ∫ x, χ x ^ 2 * |⟪W x, curlField (quadraticReceiver V W) x⟫_ℝ| := by
        simp only [abs_mul, abs_sq]
      _ ≤ ∫ x, (p * (χ x ^ 2 * hessianSq V x) +
          p * (χ x ^ 2 * derivativeSq (curlField W) x) +
          c * (χ x ^ 2 * ‖curlField W x‖ ^ 2 + χ x ^ 2 * derivativeSq V x)) :=
        integral_mono hAbs hbound hpoint
      _ = _ := by
        have h1 := integral_add (hHi.const_mul p) (hZi.const_mul p)
        have h2 := integral_add ((hHi.const_mul p).add (hZi.const_mul p)) ((hYi.add hGi).const_mul c)
        have h3 := integral_add hYi hGi
        simp only [Pi.add_apply] at h1 h2 h3
        rw [h2, h1, integral_const_mul, integral_const_mul, integral_const_mul, h3]
  rw [quadratic_stretching_ibp χ V W hχ hc hV hW]
  calc
    _ ≤ |∫ x, χ x ^ 2 * ⟪W x, curlField (quadraticReceiver V W) x⟫_ℝ| +
        |2 * ∫ x, χ x * ⟪W x, cross (gradient χ x) (quadraticReceiver V W x)⟫_ℝ| := abs_add_le _ _
    _ ≤ _ := by
      simpa only [c, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] using
        add_le_add hJ (le_refl (2 * |∫ x, χ x * ⟪W x, cross (gradient χ x) (quadraticReceiver V W x)⟫_ℝ|))

/-- Div-curl recovery turns both actual velocity derivative energies into
vorticity energies, while retaining every cutoff integral. -/
theorem quadratic_stretching_le_curl_energies (χ : Space → ℝ) (V W : Space → Space)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    {O : Set Space} (hO : IsOpen O) (hχO : tsupport χ ⊆ O)
    (hd : ∀ x ∈ O, divergence V x = 0)
    {m p : ℝ} (hm : 0 ≤ m) (hp : 0 < p)
    (hw : ∀ x ∈ tsupport χ, ‖W x‖ ≤ m) :
    |∫ x, χ x ^ 2 * ⟪curlField W x, fderiv ℝ V x (curlField W x)⟫_ℝ| ≤
      p * (4 * (∫ x, χ x ^ 2 * derivativeSq (curlField V) x) +
        (∫ x, χ x ^ 2 * derivativeSq (curlField W) x) +
        8 * ∫ x, ‖gradient χ x‖ ^ 2 * derivativeSq V x) +
      (18 / p) * m ^ 2 * ((∫ x, χ x ^ 2 * ‖curlField W x‖ ^ 2) +
        4 * (∫ x, χ x ^ 2 * ‖curlField V x‖ ^ 2) +
        8 * ∫ x, ‖gradient χ x‖ ^ 2 * ‖V x‖ ^ 2) +
      2 * |∫ x, χ x * ⟪W x, cross (gradient χ x) (quadraticReceiver V W x)⟫_ℝ| := by
  have hh := quadratic_stretching_young χ V W hχ hc hV hW hm hp hw
  have hH := weighted_hessianSq_le χ V hχ hc hV hO hχO hd
  have hG := weighted_derivativeSq_le χ V hχ hc hV (fun x hx => hd x (hχO hx))
  have hH' := mul_le_mul_of_nonneg_left hH hp.le
  have hG' := mul_le_mul_of_nonneg_left hG (show 0 ≤ (18 / p) * m ^ 2 by positivity)
  nlinarith

end Mettapedia.FluidDynamics.NavierStokes.CIVQuadraticIntegralBound
