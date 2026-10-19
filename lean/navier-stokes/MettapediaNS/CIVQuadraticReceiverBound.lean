import MettapediaNS.CIVWeightedCurlIBP
import MettapediaNS.CIVWeightedAngularTensor

/-!
# Universal pointwise payment for the actual quadratic receiver

All derivative energies are formed from the original spatial derivatives.
The operator norm is bounded by the physical Frobenius energy; it is not
silently substituted for the weighted angular-defect norm.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVQuadraticReceiverBound

open Set MeasureTheory
open _root_.NavierStokes.ProblemStatement (coordinateVector)
open SwirlBudget CIVAngularTensor CIVWeightedAngularTensor CIVSecondDivCurl CIVWeightedCurlIBP
open EulerSmoothLimit EulerMeanVectorIdentities EulerMeanCutoffCurl
open scoped ContDiff InnerProductSpace

/-- The ordinary basis expansion gives the actual Frobenius application bound. -/
theorem norm_apply_sq_le_frobenius (A : Space →L[ℝ] Space) (z : Space) :
    ‖A z‖ ^ 2 ≤ (∑ i : Fin 3, ‖A (e i)‖ ^ 2) * ‖z‖ ^ 2 := by
  have hz : ∑ i : Fin 3, z i • e i = z := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
      e, coordinateVector] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr z
  have hn : ‖A z‖ ≤ ∑ i : Fin 3, ‖z i‖ * ‖A (e i)‖ := by
    calc
      _ = ‖A (∑ i : Fin 3, z i • e i)‖ := by rw [hz]
      _ = ‖∑ i : Fin 3, z i • A (e i)‖ := by simp only [map_sum, map_smul]
      _ ≤ ∑ i : Fin 3, ‖z i • A (e i)‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_smul]
  calc
    _ ≤ (∑ i : Fin 3, ‖z i‖ * ‖A (e i)‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => by positivity))).2 hn
    _ ≤ (∑ i : Fin 3, ‖z i‖ ^ 2) * (∑ i : Fin 3, ‖A (e i)‖ ^ 2) := by
      simpa only [Finset.mem_univ, Finset.sum_const_zero, Finset.sum_filter] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin 3 => ‖z i‖) (fun i => ‖A (e i)‖)
    _ = _ := by rw [← EuclideanSpace.norm_sq_eq]; ring

theorem opNorm_sq_le_frobenius (A : Space →L[ℝ] Space) :
    ‖A‖ ^ 2 ≤ ∑ i : Fin 3, ‖A (e i)‖ ^ 2 := by
  let S := ∑ i : Fin 3, ‖A (e i)‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hn : ‖A‖ ≤ Real.sqrt S := by
    apply ContinuousLinearMap.opNorm_le_bound A (Real.sqrt_nonneg S)
    intro z
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
    rw [mul_pow, Real.sq_sqrt hS]
    exact norm_apply_sq_le_frobenius A z
  calc
    _ ≤ (Real.sqrt S) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hn
    _ = _ := Real.sq_sqrt hS

private theorem norm_add_sq_le_two (a b : Space) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have ht := norm_add_le a b
  have hs : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2 ht
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- Both product derivatives of Dv applied to the true curl w are retained. -/
theorem derivativeSq_quadraticReceiver_le (V W : Space → Space)
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) (x : Space) :
    derivativeSq (quadraticReceiver V W) x ≤
      2 * hessianSq V x * ‖curlField W x‖ ^ 2 +
        2 * derivativeSq V x * derivativeSq (curlField W) x := by
  have hDV : DifferentiableAt ℝ (fderiv ℝ V) x :=
    ((hV.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt
  have hZ : DifferentiableAt ℝ (curlField W) x := (curlField_smooth hW).differentiable (by simp) x
  have hD : fderiv ℝ (quadraticReceiver V W) x =
      (fderiv ℝ V x).comp (fderiv ℝ (curlField W) x) +
        (fderiv ℝ (fderiv ℝ V) x).flip (curlField W x) :=
    fderiv_clm_apply hDV hZ
  have hcol (i : Fin 3) : fderiv ℝ (quadraticReceiver V W) x (e i) =
      fderiv ℝ V x (fderiv ℝ (curlField W) x (e i)) +
        fderiv ℝ (vectorPartial V i) x (curlField W x) := by
    rw [hD, fderiv_vectorPartial V hV]
    rfl
  have hi (i : Fin 3) : ‖fderiv ℝ (quadraticReceiver V W) x (e i)‖ ^ 2 ≤
      2 * derivativeSq V x * ‖fderiv ℝ (curlField W) x (e i)‖ ^ 2 +
        2 * derivativeSq (vectorPartial V i) x * ‖curlField W x‖ ^ 2 := by
    rw [hcol]
    have h1 := norm_apply_sq_le_frobenius (fderiv ℝ V x) (fderiv ℝ (curlField W) x (e i))
    have h2 := norm_apply_sq_le_frobenius (fderiv ℝ (vectorPartial V i) x) (curlField W x)
    change _ ≤ derivativeSq V x * _ at h1
    change _ ≤ derivativeSq (vectorPartial V i) x * _ at h2
    exact (norm_add_sq_le_two _ _).trans (by linarith)
  calc
    _ ≤ ∑ i : Fin 3, (2 * derivativeSq V x * ‖fderiv ℝ (curlField W) x (e i)‖ ^ 2 +
        2 * derivativeSq (vectorPartial V i) x * ‖curlField W x‖ ^ 2) :=
      Finset.sum_le_sum (fun i _ => hi i)
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        hessianSq, derivativeSq]
      ring

theorem curl_quadraticReceiver_sq_le (V W : Space → Space)
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) (x : Space) :
    ‖curlField (quadraticReceiver V W) x‖ ^ 2 ≤
      72 * (hessianSq V x * ‖curlField W x‖ ^ 2 +
        derivativeSq V x * derivativeSq (curlField W) x) := by
  have hA := quadraticReceiver_smooth hV hW
  have hc := norm_vectorCurl_le (quadraticReceiver V W) x (hA.differentiable (by simp) x)
  rw [← WholeSpaceBKM.curlField_eq_vectorCurl (hA.differentiable (by simp) x)] at hc
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).2 hc
  have ho := opNorm_sq_le_frobenius (fderiv ℝ (quadraticReceiver V W) x)
  change _ ≤ derivativeSq (quadraticReceiver V W) x at ho
  have hd := derivativeSq_quadraticReceiver_le V W hV hW x
  nlinarith

private theorem young_of_square {T X Y c p : ℝ}
    (hT : 0 ≤ T) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hc : 0 ≤ c) (hp : 0 < p)
    (h : T ^ 2 ≤ 4 * c * X * Y) : T ≤ p * X + c / p * Y := by
  have hR : 0 ≤ p * X + c / p * Y := by positivity
  have he : (p * X) * (c / p * Y) = c * X * Y := by field_simp
  apply (sq_le_sq₀ hT hR).1
  nlinarith [sq_nonneg (p * X - c / p * Y)]

/-- Pointwise Young payment with a universal numerical coefficient.
The fluctuation amplitude and every original derivative remain visible. -/
theorem receiver_inner_young (V W : Space → Space)
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) (x : Space)
    {p : ℝ} (hp : 0 < p) :
    |⟪W x, curlField (quadraticReceiver V W) x⟫_ℝ| ≤
      p * (hessianSq V x + derivativeSq (curlField W) x) +
        (18 / p) * ‖W x‖ ^ 2 * (‖curlField W x‖ ^ 2 + derivativeSq V x) := by
  let X := hessianSq V x + derivativeSq (curlField W) x
  let Y := ‖curlField W x‖ ^ 2 + derivativeSq V x
  have hH : 0 ≤ hessianSq V x := Finset.sum_nonneg (fun _ _ => derivativeSq_nonneg _ _)
  have hG := derivativeSq_nonneg V x
  have hZ := derivativeSq_nonneg (curlField W) x
  have hX : 0 ≤ X := add_nonneg hH hZ
  have hY : 0 ≤ Y := add_nonneg (sq_nonneg _) hG
  have hxy : hessianSq V x * ‖curlField W x‖ ^ 2 +
      derivativeSq V x * derivativeSq (curlField W) x ≤ X * Y := by
    dsimp [X, Y]
    nlinarith [mul_nonneg hH hG, mul_nonneg hZ (sq_nonneg ‖curlField W x‖)]
  have hi := abs_real_inner_le_norm (W x) (curlField (quadraticReceiver V W) x)
  have hisq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 hi
  have hc := curl_quadraticReceiver_sq_le V W hV hW x
  have ht : |⟪W x, curlField (quadraticReceiver V W) x⟫_ℝ| ^ 2 ≤
      4 * (18 * ‖W x‖ ^ 2) * X * Y := by
    calc
      _ ≤ ‖W x‖ ^ 2 * ‖curlField (quadraticReceiver V W) x‖ ^ 2 := by
        simpa only [mul_pow] using hisq
      _ ≤ ‖W x‖ ^ 2 * (72 * (hessianSq V x * ‖curlField W x‖ ^ 2 +
          derivativeSq V x * derivativeSq (curlField W) x)) :=
        mul_le_mul_of_nonneg_left hc (sq_nonneg _)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hxy (show 0 ≤ 72 * ‖W x‖ ^ 2 by positivity)]
  have hh := young_of_square (abs_nonneg _) hX hY (show 0 ≤ 18 * ‖W x‖ ^ 2 by positivity) hp ht
  dsimp only [X, Y] at hh
  convert! hh using 1
  ring

end Mettapedia.FluidDynamics.NavierStokes.CIVQuadraticReceiverBound
