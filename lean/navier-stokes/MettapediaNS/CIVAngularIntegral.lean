import MettapediaNS.CIVAngularStretching
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spatial integrals of the actual angular projection

The scalar and vector angular means use the same rotations of Euclidean
space and the same measure. Rotations preserve physical balls and their
volume. Fubini therefore converts the orbitwise identities to the
localized spatial integrals used in the enstrophy estimate.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVAngularIntegral

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.ProblemStatement
open SwirlBudget AveragedSwirl CIVAngularMean CIVAngularCurl CIVAngularStretching CirculationFlux
open scoped Topology ContDiff InnerProductSpace

/-- The same concrete rotation is an isometry of the physical space. -/
def rotEquiv (θ : ℝ) : Space ≃ₗᵢ[ℝ] Space :=
  { toLinearEquiv :=
      { toFun := rot θ
        invFun := rot (-θ)
        left_inv := by intro x; rw [rot_rot, neg_add_cancel, rot_zero]
        right_inv := by intro x; rw [rot_rot, add_neg_cancel, rot_zero]
        map_add' := rot_add θ
        map_smul' := by intro c x; exact rot_smul θ c x }
    norm_map' := norm_rot θ }

theorem integral_comp_rot_closedBall (f : Space → ℝ) (θ R : ℝ) :
    (∫ x in closedBall (0 : Space) R, f (rot θ x)) =
      ∫ x in closedBall (0 : Space) R, f x := by
  have hp : rotEquiv θ ⁻¹' closedBall (0 : Space) R = closedBall (0 : Space) R := by
    ext x
    simp only [mem_preimage, mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
  have hh := (rotEquiv θ).measurePreserving.setIntegral_preimage_emb
    (rotEquiv θ).toHomeomorph.measurableEmbedding f (closedBall (0 : Space) R)
  rw [hp] at hh
  exact hh

/-- No spatial averaging defect or cutoff constant arises from Fubini. -/
theorem integral_scalarMean_closedBall {f : Space → ℝ} (hf : Continuous f) (R : ℝ) :
    (∫ x in closedBall (0 : Space) R, scalarMean f x) =
      ∫ x in closedBall (0 : Space) R, f x := by
  have hc : Continuous (fun q : Space × ℝ => f (rot q.2 q.1)) := by fun_prop
  have hi : Integrable (fun q : Space × ℝ => f (rot q.2 q.1))
      ((volume.restrict (closedBall (0 : Space) R)).prod
        (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact
      ((isCompact_closedBall (0 : Space) R).prod isCompact_Icc)).mono_set
      (Set.prod_mono Subset.rfl Ioc_subset_Icc_self)
  simp only [scalarMean, circleInt, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [integral_const_mul, integral_integral_swap hi]
  simp only [integral_comp_rot_closedBall, integral_const, measureReal_def,
    Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul]
  field_simp

/-- Exact weighted orthogonality on a physical ball. -/
theorem weighted_norm_sq_split {U : Space → Space} (hU : Continuous U)
    {χ : Space → ℝ} (hχc : Continuous χ) (hχ : ∀ θ y, χ (rot θ y) = χ y) (R : ℝ) :
    (∫ x in closedBall (0 : Space) R, χ x ^ 2 * ‖U x‖ ^ 2) =
      (∫ x in closedBall (0 : Space) R, χ x ^ 2 * ‖meanVel U x‖ ^ 2) +
        ∫ x in closedBall (0 : Space) R, χ x ^ 2 * ‖U x - meanVel U x‖ ^ 2 := by
  have hv := meanVel_continuous hU
  have hw := hU.sub hv
  have hR := isCompact_closedBall (0 : Space) R
  have hχ2 : ∀ θ y, χ (rot θ y) ^ 2 = χ y ^ 2 := fun θ y => congrArg (· ^ 2) (hχ θ y)
  have hfc : Continuous (fun x => χ x ^ 2 * ‖U x‖ ^ 2) := (hχc.pow 2).mul (hU.norm.pow 2)
  have hvc : Continuous (fun x => χ x ^ 2 * ‖meanVel U x‖ ^ 2) :=
    (hχc.pow 2).mul (hv.norm.pow 2)
  have hwc : Continuous (fun x => χ x ^ 2 * ‖U x - meanVel U x‖ ^ 2) :=
    (hχc.pow 2).mul (hw.norm.pow 2)
  calc
    _ = ∫ x in closedBall (0 : Space) R,
        scalarMean (fun y => χ y ^ 2 * ‖U y‖ ^ 2) x :=
      (integral_scalarMean_closedBall hfc R).symm
    _ = ∫ x in closedBall (0 : Space) R,
        (χ x ^ 2 * ‖meanVel U x‖ ^ 2 +
          scalarMean (fun y => χ y ^ 2 * ‖U y - meanVel U y‖ ^ 2) x) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [scalarMean_mul_invariant (fun y => χ y ^ 2) _ hχ2,
        scalarMean_mul_invariant (fun y => χ y ^ 2) _ hχ2,
        scalarMean_norm_sq_split hU]
      ring
    _ = _ := by
      rw [integral_add (hvc.continuousOn.integrableOn_compact hR)
        ((continuous_scalarMean hwc).continuousOn.integrableOn_compact hR),
        integral_scalarMean_closedBall hwc R]

/-- The mean and fluctuation each contract the SAME weighted energy. -/
theorem weighted_norm_sq_contractions {U : Space → Space} (hU : Continuous U)
    {χ : Space → ℝ} (hχc : Continuous χ) (hχ : ∀ θ y, χ (rot θ y) = χ y) (R : ℝ) :
    (∫ x in closedBall (0 : Space) R, χ x ^ 2 * ‖meanVel U x‖ ^ 2) ≤
      (∫ x in closedBall (0 : Space) R, χ x ^ 2 * ‖U x‖ ^ 2) ∧
      (∫ x in closedBall (0 : Space) R, χ x ^ 2 * ‖U x - meanVel U x‖ ^ 2) ≤
        ∫ x in closedBall (0 : Space) R, χ x ^ 2 * ‖U x‖ ^ 2 := by
  have hh := weighted_norm_sq_split hU hχc hχ R
  have hm : 0 ≤ ∫ x in closedBall (0 : Space) R, χ x ^ 2 * ‖meanVel U x‖ ^ 2 :=
    integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hw : 0 ≤ ∫ x in closedBall (0 : Space) R, χ x ^ 2 * ‖U x - meanVel U x‖ ^ 2 :=
    integral_nonneg (fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  constructor <;> linarith

/-- The actual mean and fluctuation vorticities contract one enstrophy. -/
theorem weighted_enstrophy_contractions {U : Space → Space} (hU : ContDiff ℝ 1 U)
    {χ : Space → ℝ} (hχc : Continuous χ) (hχ : ∀ θ y, χ (rot θ y) = χ y) (R : ℝ) :
    (∫ x in closedBall (0 : Space) R, χ x ^ 2 * ‖curlField (meanVel U) x‖ ^ 2) ≤
      (∫ x in closedBall (0 : Space) R, χ x ^ 2 * ‖curlField U x‖ ^ 2) ∧
      (∫ x in closedBall (0 : Space) R,
        χ x ^ 2 * ‖curlField (fun y => U y - meanVel U y) x‖ ^ 2) ≤
        ∫ x in closedBall (0 : Space) R, χ x ^ 2 * ‖curlField U x‖ ^ 2 := by
  have hv := contDiff_meanVel hU
  have hc (x : Space) : curlField (fun y => U y - meanVel U y) x =
      curlField U x - meanVel (curlField U) x := by
    rw [curlField_sub (hU.differentiable (by norm_num) x)
      (hv.differentiable (by norm_num) x), curlField_meanVel hU]
  simpa only [curlField_meanVel hU, hc] using
    weighted_norm_sq_contractions (continuous_curlField hU) hχc hχ R

/-- The spatial cubic identity retains BOTH defect terms and has
coefficient one for every invariant cutoff. -/
theorem weighted_stretching_integral_split {U : Space → Space} (hU : ContDiff ℝ 1 U)
    {χ : Space → ℝ} (hχc : Continuous χ) (hχ : ∀ θ y, χ (rot θ y) = χ y) (R : ℝ) :
    let v := meanVel U
    let w := fun y => U y - v y
    let Ω := curlField U
    let e := curlField v
    let ζ := curlField w
    (∫ x in closedBall (0 : Space) R, χ x ^ 2 * ⟪Ω x, fderiv ℝ U x (Ω x)⟫_ℝ) =
      (∫ x in closedBall (0 : Space) R, χ x ^ 2 * ⟪e x, fderiv ℝ v x (e x)⟫_ℝ) +
        (∫ x in closedBall (0 : Space) R, χ x ^ 2 * ⟪ζ x, fderiv ℝ v x (ζ x)⟫_ℝ) +
        ∫ x in closedBall (0 : Space) R, χ x ^ 2 * ⟪Ω x, fderiv ℝ w x (Ω x)⟫_ℝ := by
  let v := meanVel U
  let w := fun y => U y - v y
  let Ω := curlField U
  let e := curlField v
  let ζ := curlField w
  let f := fun x => χ x ^ 2 * ⟪Ω x, fderiv ℝ U x (Ω x)⟫_ℝ
  let f0 := fun x => χ x ^ 2 * ⟪e x, fderiv ℝ v x (e x)⟫_ℝ
  let f1 := fun x => χ x ^ 2 * ⟪ζ x, fderiv ℝ v x (ζ x)⟫_ℝ
  let f2 := fun x => χ x ^ 2 * ⟪Ω x, fderiv ℝ w x (Ω x)⟫_ℝ
  change (∫ x in closedBall (0 : Space) R, f x) =
    (∫ x in closedBall (0 : Space) R, f0 x) +
      (∫ x in closedBall (0 : Space) R, f1 x) + ∫ x in closedBall (0 : Space) R, f2 x
  have hv : ContDiff ℝ 1 v := contDiff_meanVel hU
  have hw : ContDiff ℝ 1 w := hU.sub hv
  have hΩ : Continuous Ω := continuous_curlField hU
  have he : Continuous e := continuous_curlField hv
  have hζ : Continuous ζ := continuous_curlField hw
  have hχ2 := hχc.pow 2
  have hf : Continuous f :=
    hχ2.mul (hΩ.inner ((hU.continuous_fderiv (by norm_num)).clm_apply hΩ))
  have hf0 : Continuous f0 :=
    hχ2.mul (he.inner ((hv.continuous_fderiv (by norm_num)).clm_apply he))
  have hf1 : Continuous f1 :=
    hχ2.mul (hζ.inner ((hv.continuous_fderiv (by norm_num)).clm_apply hζ))
  have hf2 : Continuous f2 :=
    hχ2.mul (hΩ.inner ((hw.continuous_fderiv (by norm_num)).clm_apply hΩ))
  have hR := isCompact_closedBall (0 : Space) R
  have hm1 := (continuous_scalarMean hf1).continuousOn.integrableOn_compact (μ := volume) hR
  have hm2 := (continuous_scalarMean hf2).continuousOn.integrableOn_compact (μ := volume) hR
  have hm0 := hf0.continuousOn.integrableOn_compact (μ := volume) hR
  calc
    _ = ∫ x in closedBall (0 : Space) R, scalarMean f x :=
      (integral_scalarMean_closedBall hf R).symm
    _ = ∫ x in closedBall (0 : Space) R,
        (f0 x + scalarMean f1 x + scalarMean f2 x) := by
      apply integral_congr_ae
      exact Eventually.of_forall (actual_weighted_stretching_split hU χ hχ)
    _ = _ := by
      have ha := integral_add (hm0.add hm1) hm2
      have hb := integral_add hm0 hm1
      simp only [Pi.add_apply] at ha hb
      rw [ha, hb,
        integral_scalarMean_closedBall hf1 R, integral_scalarMean_closedBall hf2 R]

end Mettapedia.FluidDynamics.NavierStokes.CIVAngularIntegral
