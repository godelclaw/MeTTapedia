import MettapediaNS.CIVCompactDivCurl
import Euler.PacketCrossProduct

/-!
# Div-curl recovery with explicit cutoff cost

The principal coefficient is independent of the scalar cutoff. Its
derivatives appear in a separate, literal integral. No uniform bound on
that remainder or on a terminal-time fluid history is assumed here.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVCutoffDivCurl

open Set MeasureTheory
open _root_.NavierStokes.ProblemStatement (coordinateVector)
open SwirlBudget CIVAngularCurl CIVAngularTensor CIVCompactDivCurl
open EulerSmoothLimit EulerVectorCalculus EulerMeanHarmonic EulerMeanVectorIdentities
open EulerMeanSolenoidal EulerMeanCutoffCurl
open EulerPacketCrossProduct
open scoped Topology ContDiff InnerProductSpace

private theorem norm_add_sq_le_two (a b : Space) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have ht := norm_add_le a b
  have hs : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2 ht
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

theorem gradient_sq_eq_sum (χ : Space → ℝ) (x : Space) :
    ‖gradient χ x‖ ^ 2 = ∑ i : Fin 3, (fderiv ℝ χ x (e i)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [gradient_coordinate, partialDerivative, e, coordinateVector]

/-- The product-rule curl uses the actual scalar gradient and vector cross product. -/
theorem curl_cutoff (χ : Space → ℝ) (V : Space → Space) (x : Space)
    (hχ : DifferentiableAt ℝ χ x) (hV : DifferentiableAt ℝ V x) :
    curlField (fun y => χ y • V y) x =
      χ x • curlField V x + cross (gradient χ x) (V x) := by
  have hr : curlLinear ((fderiv ℝ χ x).smulRight (V x)) =
      cross (gradient χ x) (V x) := by
    ext i
    fin_cases i <;>
      simp [curlLinear_apply, cross, cross_apply, gradient_coordinate,
        partialDerivative, e, coordinateVector]
  rw [← curlLinear_fderiv, fderiv_fun_smul hχ hV, map_add, map_smul,
    curlLinear_fderiv, hr]

/-- Divergence retains the scalar-gradient boundary term. -/
theorem divergence_cutoff (χ : Space → ℝ) (V : Space → Space) (x : Space)
    (hχ : DifferentiableAt ℝ χ x) (hV : DifferentiableAt ℝ V x) :
    divergence (fun y => χ y • V y) x =
      χ x * divergence V x + ⟪gradient χ x, V x⟫_ℝ := by
  simp only [divergence_eq_coordinate_sum, fderiv_fun_smul hχ hV,
    add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
  apply Finset.sum_congr rfl
  intro i _
  rw [gradient_coordinate]
  simp only [partialDerivative, mul_comm]

/-- A pointwise recovery step for the original derivative, not a supplied tensor. -/
theorem derivativeSq_cutoff_bound (χ : Space → ℝ) (V : Space → Space) (x : Space)
    (hχ : DifferentiableAt ℝ χ x) (hV : DifferentiableAt ℝ V x) :
    (χ x) ^ 2 * derivativeSq V x ≤
      2 * derivativeSq (fun y => χ y • V y) x +
        2 * ‖gradient χ x‖ ^ 2 * ‖V x‖ ^ 2 := by
  have hi (i : Fin 3) : (χ x) ^ 2 * ‖fderiv ℝ V x (e i)‖ ^ 2 ≤
      2 * ‖fderiv ℝ (fun y => χ y • V y) x (e i)‖ ^ 2 +
        2 * (fderiv ℝ χ x (e i)) ^ 2 * ‖V x‖ ^ 2 := by
    have heq : χ x • fderiv ℝ V x (e i) =
        fderiv ℝ (fun y => χ y • V y) x (e i) -
          fderiv ℝ χ x (e i) • V x := by
      rw [fderiv_fun_smul hχ hV]
      simp
    have hh := norm_add_sq_le_two
      (fderiv ℝ (fun y => χ y • V y) x (e i))
      (-(fderiv ℝ χ x (e i) • V x))
    rw [← sub_eq_add_neg, ← heq] at hh
    simpa only [norm_smul, norm_neg, mul_pow, Real.norm_eq_abs, sq_abs, mul_assoc] using hh
  calc
    _ = ∑ i : Fin 3, (χ x) ^ 2 * ‖fderiv ℝ V x (e i)‖ ^ 2 := by
      rw [derivativeSq, Finset.mul_sum]
    _ ≤ ∑ i : Fin 3, (2 * ‖fderiv ℝ (fun y => χ y • V y) x (e i)‖ ^ 2 +
        2 * (fderiv ℝ χ x (e i)) ^ 2 * ‖V x‖ ^ 2) := Finset.sum_le_sum (fun i _ => hi i)
    _ = _ := by
      rw [gradient_sq_eq_sum]
      simp only [derivativeSq, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]

theorem curl_sq_cutoff_bound (χ : Space → ℝ) (V : Space → Space) (x : Space)
    (hχ : DifferentiableAt ℝ χ x) (hV : DifferentiableAt ℝ V x) :
    ‖curlField (fun y => χ y • V y) x‖ ^ 2 ≤
      2 * (χ x) ^ 2 * ‖curlField V x‖ ^ 2 + 2 * ‖gradient χ x‖ ^ 2 * ‖V x‖ ^ 2 := by
  rw [curl_cutoff χ V x hχ hV]
  have hs := norm_add_sq_le_two (χ x • curlField V x) (cross (gradient χ x) (V x))
  have hc := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
    (cross_norm_le (gradient χ x) (V x))
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hs hc
  nlinarith

theorem divergence_sq_cutoff_bound (χ : Space → ℝ) (V : Space → Space) (x : Space)
    (hχ : DifferentiableAt ℝ χ x) (hV : DifferentiableAt ℝ V x)
    (hd : χ x * divergence V x = 0) :
    (divergence (fun y => χ y • V y) x) ^ 2 ≤ ‖gradient χ x‖ ^ 2 * ‖V x‖ ^ 2 := by
  rw [divergence_cutoff χ V x hχ hV, hd, zero_add]
  have hh := abs_real_inner_le_norm (gradient χ x) (V x)
  have hs := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 hh
  simpa only [sq_abs, mul_pow] using hs

/-- A continuous observation multiplied by the squared compact cutoff is integrable. -/
theorem weighted_integrable {χ : Space → ℝ}
    (hχ : Continuous χ) (hc : HasCompactSupport χ)
    {q : Space → ℝ} (hq : Continuous q) : Integrable (fun x => χ x ^ 2 * q x) := by
  have hh : HasCompactSupport (fun x => χ x ^ 2) :=
    hc.comp_left (g := fun a : ℝ => a ^ 2) (by simp)
  exact ((hχ.pow 2).mul hq).integrable_of_hasCompactSupport hh.mul_right

private theorem derivativeSq_integrable {F : Space → Space}
    (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    Integrable (derivativeSq F) := by
  have hh : HasCompactSupport (derivativeSq F) :=
    (hc.fderiv ℝ).comp_left
      (g := fun A : Space →L[ℝ] Space => ∑ i : Fin 3, ‖A (e i)‖ ^ 2) (by simp)
  exact (continuous_derivativeSq (hF.of_le (by simp))).integrable_of_hasCompactSupport hh

private theorem curlSq_integrable {F : Space → Space}
    (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    Integrable (fun x => ‖curlField F x‖ ^ 2) := by
  have he : curlField F = vectorCurl F := funext fun x =>
    WholeSpaceBKM.curlField_eq_vectorCurl (hF.differentiable (by simp) x)
  rw [he]
  exact vector_sq_integrable (vectorCurl_smooth F hF).continuous (vectorCurl_compact F hc)

private theorem divSq_integrable {F : Space → Space}
    (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    Integrable (fun x => (divergence F x) ^ 2) := by
  exact scalar_sq_integrable (divergence_smooth F hF).continuous (divergence_compact F hF hc)

/-- The literal cutoff-gradient remainder is integrable at each smooth time. -/
theorem remainder_integrable {χ : Space → ℝ} {V : Space → Space}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hV : Continuous V) :
    Integrable (fun x => ‖gradient χ x‖ ^ 2 * ‖V x‖ ^ 2) := by
  have hgc : HasCompactSupport (fun x => ‖gradient χ x‖ ^ 2) :=
    (compactSupport_gradient hc).comp_left (g := fun a : Space => ‖a‖ ^ 2) (by simp)
  exact (((contDiff_gradient hχ).continuous.norm.pow 2).mul
    (hV.norm.pow 2)).integrable_of_hasCompactSupport hgc.mul_right

/-- Universal-principal local div-curl recovery. Solenoidality is needed
only on the cutoff support; the field can be an arbitrary smooth extension
outside it. The complete cutoff remainder is retained. -/
theorem weighted_derivativeSq_le (χ : Space → ℝ) (V : Space → Space)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hV : ContDiff ℝ ∞ V)
    (hd : ∀ x ∈ tsupport χ, divergence V x = 0) :
    (∫ x, χ x ^ 2 * derivativeSq V x) ≤
      4 * (∫ x, χ x ^ 2 * ‖curlField V x‖ ^ 2) +
        8 * ∫ x, ‖gradient χ x‖ ^ 2 * ‖V x‖ ^ 2 := by
  let F := fun x => χ x • V x
  let R := fun x => ‖gradient χ x‖ ^ 2 * ‖V x‖ ^ 2
  have hFs : ContDiff ℝ ∞ F := hχ.smul hV
  have hFc : HasCompactSupport F := hc.smul_right
  have hχd (x : Space) := hχ.differentiable (by simp) x
  have hVd (x : Space) := hV.differentiable (by simp) x
  have hdχ (x : Space) : χ x * divergence V x = 0 := by
    by_cases hx : x ∈ tsupport χ
    · rw [hd x hx, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hA := weighted_integrable hχ.continuous hc
    (continuous_derivativeSq (hV.of_le (by simp)))
  have hB : Integrable (fun x => χ x ^ 2 * ‖curlField V x‖ ^ 2) :=
    weighted_integrable hχ.continuous hc
      ((continuous_curlField (hV.of_le (by simp))).norm.pow 2)
  have hR : Integrable R := remainder_integrable hχ hc hV.continuous
  have hDF := derivativeSq_integrable hFs hFc
  have hCF := curlSq_integrable hFs hFc
  have hdivF := divSq_integrable hFs hFc
  have hrecover : (∫ x, χ x ^ 2 * derivativeSq V x) ≤
      2 * (∫ x, derivativeSq F x) + 2 * ∫ x, R x := by
    calc
      _ ≤ ∫ x, (2 * derivativeSq F x + 2 * R x) :=
        integral_mono hA ((hDF.const_mul 2).add (hR.const_mul 2))
          (fun x => by simpa only [F, R, mul_assoc] using
            derivativeSq_cutoff_bound χ V x (hχd x) (hVd x))
      _ = _ := by rw [integral_add (hDF.const_mul 2) (hR.const_mul 2),
        integral_const_mul, integral_const_mul]
  have hcurl : (∫ x, ‖curlField F x‖ ^ 2) ≤
      2 * (∫ x, χ x ^ 2 * ‖curlField V x‖ ^ 2) + 2 * ∫ x, R x := by
    calc
      _ ≤ ∫ x, (2 * (χ x ^ 2 * ‖curlField V x‖ ^ 2) + 2 * R x) := by
        apply integral_mono hCF ((hB.const_mul 2).add (hR.const_mul 2))
        intro x
        convert! curl_sq_cutoff_bound χ V x (hχd x) (hVd x) using 1
        simp only [R, Pi.add_apply, mul_assoc]
      _ = _ := by rw [integral_add (hB.const_mul 2) (hR.const_mul 2),
        integral_const_mul, integral_const_mul]
  have hdiv : (∫ x, (divergence F x) ^ 2) ≤ ∫ x, R x := by
    apply integral_mono hdivF hR
    intro x
    exact divergence_sq_cutoff_bound χ V x (hχd x) (hVd x) (hdχ x)
  have hh := derivativeSq_integral_eq_curl_div F hFs hFc
  rw [integral_add hCF hdivF] at hh
  change _ ≤ 4 * (∫ x, χ x ^ 2 * ‖curlField V x‖ ^ 2) + 8 * ∫ x, R x
  linarith

end Mettapedia.FluidDynamics.NavierStokes.CIVCutoffDivCurl
