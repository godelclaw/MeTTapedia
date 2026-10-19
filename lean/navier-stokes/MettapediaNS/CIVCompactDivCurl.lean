import MettapediaNS.CIVAngularTensor
import MettapediaNS.WholeSpaceBKM
import Euler.MeanCurlIntegration

/-!
# Compact physical div-curl energy

The derivative energy is the Frobenius sum in the actual Cartesian
basis. The identity is assembled from the upstream smooth integration
by parts and curl-curl identities, without a global fluid evolution or
an independently supplied derivative tensor.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVCompactDivCurl

open Set Filter Function MeasureTheory
open CIVAngularTensor SwirlBudget
open _root_.NavierStokes.ProblemStatement (coordinateVector)
open EulerSmoothLimit EulerVectorCalculus EulerMeanGradientTest EulerMeanSolenoidal
open EulerMeanVectorIdentities EulerMeanCurlIntegration EulerMeanCutoffCurl EulerMeanHarmonic
open scoped Topology ContDiff InnerProductSpace Laplacian

/-- The original derivative energy has the standard compact Green identity. -/
theorem derivativeSq_integral_eq_neg_laplacian (F : Space → Space)
    (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    (∫ x, derivativeSq F x) = -∫ x, ⟪F x, Δ F x⟫_ℝ := by
  let f : Test := ⟨F, hF, hc⟩
  have hi (i : Fin 3) := test_inner_integrable (partialTest f i) (partialTest f i)
  have hj (i : Fin 3) := test_inner_integrable f (partialTest (partialTest f i) i)
  calc
    _ = ∑ i : Fin 3, ∫ x, ⟪vectorPartial F i x, vectorPartial F i x⟫_ℝ := by
      have hh := integral_finsetSum Finset.univ (fun i _ => hi i)
      simpa only [partialTest, f, derivativeSq, vectorPartial, e, coordinateVector,
        real_inner_self_eq_norm_sq] using hh
    _ = ∑ i : Fin 3, -∫ x, ⟪F x, vectorPartial (vectorPartial F i) i x⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro i _
      exact directional_integration_by_parts f (partialTest f i) i
    _ = _ := by
      rw [vector_laplacian_eq_sum F hF]
      simp only [inner_sum]
      have hh := integral_finsetSum Finset.univ (fun i _ => hj i)
      change (∫ x, ∑ i : Fin 3, ⟪F x, vectorPartial (vectorPartial F i) i x⟫_ℝ) = _ at hh
      rw [hh, Finset.sum_neg_distrib]
      rfl

/-- Curl self-adjointness applied to the original field and its true curl. -/
theorem curl_energy_eq_curl_curl (F : Space → Space)
    (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    (∫ x, ‖vectorCurl F x‖ ^ 2) = ∫ x, ⟪F x, vectorCurl (vectorCurl F) x⟫_ℝ := by
  let f : Test := ⟨F, hF, hc⟩
  let c : Test := ⟨vectorCurl F, vectorCurl_smooth F hF, vectorCurl_compact F hc⟩
  have hh := integral_curl_selfadjoint f c
  change (∫ x, ⟪vectorCurl F x, vectorCurl F x⟫_ℝ) =
    ∫ x, ⟪F x, vectorCurl (vectorCurl F) x⟫_ℝ at hh
  simpa only [real_inner_self_eq_norm_sq] using hh

private theorem inner_integrable {F G : Space → Space}
    (hF : Continuous F) (hG : Continuous G)
    (hcF : HasCompactSupport F) (hcG : HasCompactSupport G) :
    Integrable (fun x => ⟪F x, G x⟫_ℝ) :=
  (hF.inner hG).integrable_of_hasCompactSupport
    (hcF.comp₂_left hcG (inner_zero_left (0 : Space)))

/-- Compact continuous physical vector fields have integrable squared norm. -/
theorem vector_sq_integrable {F : Space → Space}
    (hF : Continuous F) (hc : HasCompactSupport F) :
    Integrable (fun x => ‖F x‖ ^ 2) := by
  have hh : HasCompactSupport (fun x => ‖F x‖ ^ 2) :=
    hc.comp_left (g := fun a : Space => ‖a‖ ^ 2) (by simp)
  exact (hF.norm.pow 2).integrable_of_hasCompactSupport hh

/-- Compact continuous scalar fields have integrable square. -/
theorem scalar_sq_integrable {f : Space → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun x => (f x) ^ 2) := by
  have hh : HasCompactSupport (fun x => (f x) ^ 2) :=
    hc.comp_left (g := fun a : ℝ => a ^ 2) (by simp)
  exact (hf.pow 2).integrable_of_hasCompactSupport hh

/-- Exact div-curl recovery for an actual compact smooth vector field. -/
theorem derivativeSq_integral_eq_curl_div (F : Space → Space)
    (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    (∫ x, derivativeSq F x) = ∫ x, (‖curlField F x‖ ^ 2 + (divergence F x) ^ 2) := by
  have hG : Integrable (fun x => ⟪F x, gradient (divergence F) x⟫_ℝ) :=
    inner_integrable hF.continuous (contDiff_gradient (divergence_smooth F hF)).continuous
      hc (compactSupport_gradient (divergence_compact F hF hc))
  have hL : Integrable (fun x => ⟪F x, Δ F x⟫_ℝ) :=
    inner_integrable hF.continuous (vector_laplacian_smooth F hF).continuous
      hc (vector_laplacian_compact F hF hc)
  have hC := curl_energy_eq_curl_curl F hF hc
  rw [vectorCurl_vectorCurl F hF] at hC
  simp only [Pi.sub_apply, inner_sub_right] at hC
  rw [integral_sub hG hL] at hC
  have hD := gradient_test_integration_by_parts F hF (divergence F)
    (divergence_compact F hF hc) (divergence_smooth F hF)
  have hcomm : (fun x => ⟪gradient (divergence F) x, F x⟫_ℝ) =
      (fun x => ⟪F x, gradient (divergence F) x⟫_ℝ) := funext fun x => real_inner_comm _ _
  rw [hcomm] at hD
  have hcn : Integrable (fun x => ‖vectorCurl F x‖ ^ 2) :=
    vector_sq_integrable (vectorCurl_smooth F hF).continuous (vectorCurl_compact F hc)
  have hdn : Integrable (fun x => (divergence F x) ^ 2) :=
    scalar_sq_integrable (divergence_smooth F hF).continuous (divergence_compact F hF hc)
  have hcurl : curlField F = vectorCurl F :=
    funext fun x => WholeSpaceBKM.curlField_eq_vectorCurl (hF.differentiable (by simp) x)
  rw [hcurl, integral_add hcn hdn]
  have hgreen := derivativeSq_integral_eq_neg_laplacian F hF hc
  simp only [← pow_two] at hD
  linarith

end Mettapedia.FluidDynamics.NavierStokes.CIVCompactDivCurl
