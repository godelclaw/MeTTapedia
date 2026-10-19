import MettapediaNS.CIVSecondDivCurl

/-!
# The retained quadratic stretching and its exact cutoff term

The integration by parts transfers a genuine curl, retaining the full
derivative of the squared cutoff. Only the weighted fields must be
compactly supported. No global support of the fluctuation is imposed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVWeightedCurlIBP

open Set Filter Function MeasureTheory
open _root_.NavierStokes.ProblemStatement (coordinateVector)
open SwirlBudget CIVAngularCurl CIVAngularTensor CIVCutoffDivCurl
open EulerSmoothLimit EulerVectorCalculus EulerMeanGradientTest EulerMeanCurlIntegration
open EulerMeanVectorIdentities EulerMeanCutoffCurl EulerMeanSolenoidal
open EulerPacketCrossProduct
open scoped Topology ContDiff InnerProductSpace

/-- Smoothness of the true Cartesian curl. -/
theorem curlField_smooth {W : Space → Space} (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (curlField W) := by
  have he : curlField W = vectorCurl W := funext fun x =>
    WholeSpaceBKM.curlField_eq_vectorCurl (hW.differentiable (by simp) x)
  rw [he]
  exact vectorCurl_smooth W hW

/-- The antisymmetry responsible for the two equal cutoff contributions. -/
theorem inner_cross_skew (a b c : Space) :
    ⟪cross a b, c⟫_ℝ = -⟪b, cross a c⟫_ℝ := by
  simp [cross, cross_apply, PiLp.inner_apply, Fin.sum_univ_three]
  ring

private theorem cross_smooth {F G : Space → Space}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun x => cross (F x) (G x)) := by
  apply (contDiff_piLp 2).mpr
  intro i
  have hf (j : Fin 3) := (contDiff_piLp 2).mp hF j
  have hg (j : Fin 3) := (contDiff_piLp 2).mp hG j
  fin_cases i
  · change ContDiff ℝ ∞ (fun x => F x 1 * G x 2 - F x 2 * G x 1)
    exact ((hf 1).mul (hg 2)).sub ((hf 2).mul (hg 1))
  · change ContDiff ℝ ∞ (fun x => F x 2 * G x 0 - F x 0 * G x 2)
    exact ((hf 2).mul (hg 0)).sub ((hf 0).mul (hg 2))
  · change ContDiff ℝ ∞ (fun x => F x 0 * G x 1 - F x 1 * G x 0)
    exact ((hf 0).mul (hg 1)).sub ((hf 1).mul (hg 0))

/-- Actual weighted curl integration by parts, with the entire cutoff term. -/
theorem weighted_curl_ibp (χ : Space → ℝ) (W A : Space → Space)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hW : ContDiff ℝ ∞ W) (hA : ContDiff ℝ ∞ A) :
    (∫ x, χ x ^ 2 * ⟪curlField W x, A x⟫_ℝ) =
      (∫ x, χ x ^ 2 * ⟪W x, curlField A x⟫_ℝ) +
        2 * ∫ x, χ x * ⟪W x, cross (gradient χ x) (A x)⟫_ℝ := by
  let L := fun x => χ x • W x
  let R := fun x => χ x • A x
  have hL : ContDiff ℝ ∞ L := hχ.smul hW
  have hR : ContDiff ℝ ∞ R := hχ.smul hA
  let f : Test := ⟨L, hL, hc.smul_right⟩
  let g : Test := ⟨R, hR, hc.smul_right⟩
  have heL : curlField L = vectorCurl L := funext fun x =>
    WholeSpaceBKM.curlField_eq_vectorCurl (hL.differentiable (by simp) x)
  have heR : curlField R = vectorCurl R := funext fun x =>
    WholeSpaceBKM.curlField_eq_vectorCurl (hR.differentiable (by simp) x)
  have hh := integral_curl_selfadjoint f g
  change (∫ x, ⟪vectorCurl L x, R x⟫_ℝ) = ∫ x, ⟪L x, vectorCurl R x⟫_ℝ at hh
  rw [← heL, ← heR] at hh
  have hleft (x : Space) : ⟪curlField L x, R x⟫_ℝ =
      χ x ^ 2 * ⟪curlField W x, A x⟫_ℝ -
        χ x * ⟪W x, cross (gradient χ x) (A x)⟫_ℝ := by
    rw [show L = (fun y => χ y • W y) from rfl,
      curl_cutoff χ W x (hχ.differentiable (by simp) x) (hW.differentiable (by simp) x)]
    simp only [R, inner_add_left, real_inner_smul_left, real_inner_smul_right, inner_cross_skew]
    ring
  have hright (x : Space) : ⟪L x, curlField R x⟫_ℝ =
      χ x ^ 2 * ⟪W x, curlField A x⟫_ℝ +
        χ x * ⟪W x, cross (gradient χ x) (A x)⟫_ℝ := by
    rw [show R = (fun y => χ y • A y) from rfl,
      curl_cutoff χ A x (hχ.differentiable (by simp) x) (hA.differentiable (by simp) x)]
    simp only [L, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    ring
  have hI : Integrable (fun x => χ x ^ 2 * ⟪curlField W x, A x⟫_ℝ) :=
    weighted_integrable hχ.continuous hc ((curlField_smooth hW).continuous.inner hA.continuous)
  have hJ : Integrable (fun x => χ x ^ 2 * ⟪W x, curlField A x⟫_ℝ) :=
    weighted_integrable hχ.continuous hc (hW.continuous.inner (curlField_smooth hA).continuous)
  have hB : Integrable (fun x => χ x * ⟪W x, cross (gradient χ x) (A x)⟫_ℝ) :=
    (hχ.continuous.mul (hW.continuous.inner
      (cross_smooth (contDiff_gradient hχ) hA).continuous)).integrable_of_hasCompactSupport hc.mul_right
  simp_rw [hleft, hright] at hh
  rw [integral_sub hI hB, integral_add hJ hB] at hh
  linarith

/-- The actual vector on which the retained quadratic curl acts. -/
def quadraticReceiver (V W : Space → Space) (x : Space) : Space :=
  fderiv ℝ V x (curlField W x)

theorem quadraticReceiver_smooth {V W : Space → Space}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (quadraticReceiver V W) :=
  (hV.fderiv_right (m := ∞) (by simp)).clm_apply (curlField_smooth hW)

/-- Specialization to the genuine derivative of V applied to curl W. -/
theorem quadratic_stretching_ibp (χ : Space → ℝ) (V W : Space → Space)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    (∫ x, χ x ^ 2 * ⟪curlField W x, fderiv ℝ V x (curlField W x)⟫_ℝ) =
      (∫ x, χ x ^ 2 * ⟪W x, curlField (quadraticReceiver V W) x⟫_ℝ) +
        2 * ∫ x, χ x * ⟪W x, cross (gradient χ x) (quadraticReceiver V W x)⟫_ℝ :=
  weighted_curl_ibp χ W (quadraticReceiver V W) hχ hc hW (quadraticReceiver_smooth hV hW)

end Mettapedia.FluidDynamics.NavierStokes.CIVWeightedCurlIBP
