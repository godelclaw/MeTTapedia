import MettapediaNS.CIVMeridionalReflection

/-!
# Physical vorticity energies of the meridional component

The projection uses the same velocity and its plane reflection. Its curl
is the opposite reflection projection of the original curl. Both indices
of the derivative remain present in the weighted energy identity. These
are spatial contractions, rather than a new evolution or a decay law.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVMeridionalEnergy

open Set Filter Function MeasureTheory Metric
open SwirlBudget AveragedSwirl CIVAngularMean CIVAngularCurl CIVAngularTensor
open CIVMeridionalReflection CIVWeightedAngularTensor
open EulerSmoothLimit
open scoped Topology ContDiff InnerProductSpace

def reflectEquiv : Space ≃ₗᵢ[ℝ] Space :=
  { toLinearEquiv :=
      { toFun := reflect
        invFun := reflect
        left_inv := reflect_reflect
        right_inv := reflect_reflect
        map_add' := reflectCLM.map_add
        map_smul' := reflectCLM.map_smul }
    norm_map' := norm_reflect }

theorem integral_comp_reflect_closedBall (f : Space → ℝ) (R : ℝ) :
    (∫ x in closedBall (0 : Space) R, f (reflect x)) =
      ∫ x in closedBall (0 : Space) R, f x := by
  have hp : reflectEquiv ⁻¹' closedBall (0 : Space) R = closedBall (0 : Space) R := by
    ext x
    simp only [mem_preimage, mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
  have hh := reflectEquiv.measurePreserving.setIntegral_preimage_emb
    reflectEquiv.toHomeomorph.measurableEmbedding f (closedBall (0 : Space) R)
  rw [hp] at hh
  exact hh

private theorem norm_split (a b : Space) :
    ‖(1 / 2 : ℝ) • (a + b)‖ ^ 2 + ‖(1 / 2 : ℝ) • (a - b)‖ ^ 2 =
      (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
  have hh := parallelogram_law_with_norm ℝ a b
  simp only [norm_smul, Real.norm_eq_abs, abs_div, abs_one,
    abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  nlinarith

theorem norm_sq_split (U : Space → Space) (x : Space) :
    ‖meridional U x‖ ^ 2 + ‖swirl U x‖ ^ 2 =
      (‖U x‖ ^ 2 + ‖U (reflect x)‖ ^ 2) / 2 := by
  simpa only [meridional, swirl, reflected, norm_reflect] using norm_split (U x) (reflected U x)

theorem derivativeSq_reflected {U : Space → Space} (hU : ContDiff ℝ 1 U) (x : Space) :
    derivativeSq (reflected U) x = derivativeSq U (reflect x) := by
  simp only [derivativeSq, fderiv_reflected (hU.differentiable (by simp)), norm_reflect,
    reflect_e, Fin.sum_univ_three]
  simp

theorem derivativeSq_split {U : Space → Space} (hU : ContDiff ℝ 1 U) (x : Space) :
    derivativeSq (meridional U) x + derivativeSq (swirl U) x =
      (derivativeSq U x + derivativeSq U (reflect x)) / 2 := by
  have hi (i : Fin 3) :
      ‖fderiv ℝ (meridional U) x (e i)‖ ^ 2 + ‖fderiv ℝ (swirl U) x (e i)‖ ^ 2 =
        (‖fderiv ℝ U x (e i)‖ ^ 2 + ‖fderiv ℝ (reflected U) x (e i)‖ ^ 2) / 2 := by
    rw [fderiv_meridional hU, fderiv_swirl hU]
    exact norm_split _ _
  change (∑ i : Fin 3, ‖fderiv ℝ (meridional U) x (e i)‖ ^ 2) +
    (∑ i : Fin 3, ‖fderiv ℝ (swirl U) x (e i)‖ ^ 2) = _
  rw [← Finset.sum_add_distrib]
  simp_rw [hi]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  change (derivativeSq U x + derivativeSq (reflected U) x) / 2 = _
  rw [derivativeSq_reflected hU x]

private theorem weighted_split {f g h χ : Space → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (hχ : Continuous χ)
    (hχr : ∀ x, χ (reflect x) = χ x)
    (hs : ∀ x, g x + h x = (f x + f (reflect x)) / 2) (R : ℝ) :
    (∫ x in closedBall (0 : Space) R, χ x ^ 2 * g x) +
      (∫ x in closedBall (0 : Space) R, χ x ^ 2 * h x) =
        ∫ x in closedBall (0 : Space) R, χ x ^ 2 * f x := by
  have hc := isCompact_closedBall (0 : Space) R
  have hi0 : Integrable (fun x => χ x ^ 2 * g x) (volume.restrict (closedBall (0 : Space) R)) :=
    ((hχ.pow 2).mul hg).continuousOn.integrableOn_compact hc
  have hi1 : Integrable (fun x => χ x ^ 2 * h x) (volume.restrict (closedBall (0 : Space) R)) :=
    ((hχ.pow 2).mul hh).continuousOn.integrableOn_compact hc
  have hif : Integrable (fun x => χ x ^ 2 * f x) (volume.restrict (closedBall (0 : Space) R)) :=
    ((hχ.pow 2).mul hf).continuousOn.integrableOn_compact hc
  have hir : Integrable (fun x => χ x ^ 2 * f (reflect x)) (volume.restrict (closedBall (0 : Space) R)) :=
    ((hχ.pow 2).mul (hf.comp reflectCLM.continuous)).continuousOn.integrableOn_compact hc
  have he : (∫ x in closedBall (0 : Space) R, χ x ^ 2 * f (reflect x)) =
      ∫ x in closedBall (0 : Space) R, χ x ^ 2 * f x := by
    simpa only [hχr] using integral_comp_reflect_closedBall (fun x => χ x ^ 2 * f x) R
  rw [← integral_add hi0 hi1]
  calc
    _ = ∫ x in closedBall (0 : Space) R,
        (1 / 2 : ℝ) * (χ x ^ 2 * f x + χ x ^ 2 * f (reflect x)) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [← mul_add, hs x]
      ring
    _ = _ := by
      rw [integral_const_mul, integral_add hif hir, he]
      ring

theorem weighted_norm_sq_split {U : Space → Space} (hU : Continuous U)
    {χ : Space → ℝ} (hχ : Continuous χ) (hχr : ∀ x, χ (reflect x) = χ x) (R : ℝ) :
    (∫ x in closedBall (0 : Space) R, χ x ^ 2 * ‖meridional U x‖ ^ 2) +
      (∫ x in closedBall (0 : Space) R, χ x ^ 2 * ‖swirl U x‖ ^ 2) =
        ∫ x in closedBall (0 : Space) R, χ x ^ 2 * ‖U x‖ ^ 2 := by
  have hR : Continuous (reflected U) := reflectCLM.continuous.comp (hU.comp reflectCLM.continuous)
  have hm : Continuous (meridional U) := (hU.add hR).const_smul (1 / 2 : ℝ)
  have hs : Continuous (swirl U) := (hU.sub hR).const_smul (1 / 2 : ℝ)
  exact weighted_split (hU.norm.pow 2) (hm.norm.pow 2) (hs.norm.pow 2)
    hχ hχr (norm_sq_split U) R

theorem weighted_derivativeSq_split {U : Space → Space} (hU : ContDiff ℝ 1 U)
    {χ : Space → ℝ} (hχ : Continuous χ) (hχr : ∀ x, χ (reflect x) = χ x) (R : ℝ) :
    (∫ x in closedBall (0 : Space) R, χ x ^ 2 * derivativeSq (meridional U) x) +
      (∫ x in closedBall (0 : Space) R, χ x ^ 2 * derivativeSq (swirl U) x) =
        ∫ x in closedBall (0 : Space) R, χ x ^ 2 * derivativeSq U x :=
  weighted_split (continuous_derivativeSq hU) (continuous_derivativeSq (meridional_contDiff hU))
    (continuous_derivativeSq (swirl_contDiff hU)) hχ hχr (derivativeSq_split hU) R

/-- Both true vorticity energies of the meridional field are paid by
the same original vorticity. No independent tensor is supplied. -/
theorem meridional_vorticity_contractions {U : Space → Space} (hU : ContDiff ℝ 2 U)
    {χ : Space → ℝ} (hχ : Continuous χ) (hχr : ∀ x, χ (reflect x) = χ x) (R : ℝ) :
    (∫ x in closedBall (0 : Space) R, χ x ^ 2 * ‖curlField (meridional U) x‖ ^ 2) ≤
      (∫ x in closedBall (0 : Space) R, χ x ^ 2 * ‖curlField U x‖ ^ 2) ∧
    (∫ x in closedBall (0 : Space) R, χ x ^ 2 * derivativeSq (curlField (meridional U)) x) ≤
      ∫ x in closedBall (0 : Space) R, χ x ^ 2 * derivativeSq (curlField U) x := by
  have hC := curlField_contDiff_one hU
  have he : curlField (meridional U) = swirl (curlField U) :=
    funext (curlField_meridional (hU.of_le (by norm_num)))
  rw [he]
  have h0 := weighted_norm_sq_split hC.continuous hχ hχr R
  have h1 := weighted_derivativeSq_split hC hχ hχr R
  have hn0 : 0 ≤ ∫ x in closedBall (0 : Space) R, χ x ^ 2 * ‖meridional (curlField U) x‖ ^ 2 :=
    integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hn1 : 0 ≤ ∫ x in closedBall (0 : Space) R, χ x ^ 2 * derivativeSq (meridional (curlField U)) x :=
    integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (derivativeSq_nonneg _ _))
  constructor <;> linarith

end Mettapedia.FluidDynamics.NavierStokes.CIVMeridionalEnergy
