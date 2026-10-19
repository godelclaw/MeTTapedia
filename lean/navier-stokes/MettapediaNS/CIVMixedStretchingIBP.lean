import MettapediaNS.CIVMixedSwirlPairing

/-!
# Signed mixed stretching with the complete cutoff work

Axial integration by parts retains both derivatives of the receiver
and both derivatives of the squared cutoff. The azimuthal geometry
keeps the original field's own swirl in the two bulk pairings. Every
integral is over physical three-dimensional Euclidean volume.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVMixedStretchingIBP

open Set Filter Function MeasureTheory
open SwirlBudget AveragedSwirl CIVAngularCurl CIVAngularTensor
open CIVAxialCurl CIVMixedSwirlPairing CIVMeridionalReflection CIVWeightedCurlIBP CIVCutoffDivCurl
open EulerSmoothLimit EulerVectorCalculus EulerMeanVectorIdentities EulerMeanCurlIntegration EulerMeanGradientTest
open scoped Topology ContDiff InnerProductSpace

theorem vectorPartial_smul {f : Space → ℝ} {A : Space → Space}
    (hf : ContDiff ℝ ∞ f) (hA : ContDiff ℝ ∞ A) (i : Fin 3) (x : Space) :
    vectorPartial (fun y => f y • A y) i x =
      partialDerivative f i x • A x + f x • vectorPartial A i x := by
  unfold vectorPartial partialDerivative
  rw [fderiv_fun_smul (hf.differentiable (by simp) x) (hA.differentiable (by simp) x)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  exact add_comm _ _

/-- Only the weighted fields are compactly supported. The full cutoff
contribution has coefficient two. -/
theorem weighted_directional_ibp (χ : Space → ℝ) (V A : Space → Space) (i : Fin 3)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hV : ContDiff ℝ ∞ V) (hA : ContDiff ℝ ∞ A) :
    (∫ x, χ x ^ 2 * ⟪vectorPartial V i x, A x⟫_ℝ) =
      -(∫ x, χ x ^ 2 * ⟪V x, vectorPartial A i x⟫_ℝ) -
        2 * ∫ x, χ x * partialDerivative χ i x * ⟪V x, A x⟫_ℝ := by
  let L := fun x => χ x • V x
  let R := fun x => χ x • A x
  let f : Test := ⟨L, hχ.smul hV, hc.smul_right⟩
  let g : Test := ⟨R, hχ.smul hA, hc.smul_right⟩
  have hh := directional_integration_by_parts f g i
  change (∫ x, ⟪vectorPartial L i x, R x⟫_ℝ) = -∫ x, ⟪L x, vectorPartial R i x⟫_ℝ at hh
  have hl (x : Space) : ⟪vectorPartial L i x, R x⟫_ℝ =
      χ x ^ 2 * ⟪vectorPartial V i x, A x⟫_ℝ +
        χ x * partialDerivative χ i x * ⟪V x, A x⟫_ℝ := by
    rw [show L = (fun y => χ y • V y) from rfl, vectorPartial_smul hχ hV]
    simp only [R, inner_add_left, real_inner_smul_left, real_inner_smul_right]
    ring
  have hr (x : Space) : ⟪L x, vectorPartial R i x⟫_ℝ =
      χ x ^ 2 * ⟪V x, vectorPartial A i x⟫_ℝ +
        χ x * partialDerivative χ i x * ⟪V x, A x⟫_ℝ := by
    rw [show R = (fun y => χ y • A y) from rfl, vectorPartial_smul hχ hA]
    simp only [L, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    ring
  have hI : Integrable (fun x => χ x ^ 2 * ⟪vectorPartial V i x, A x⟫_ℝ) :=
    weighted_integrable hχ.continuous hc ((vectorPartial_smooth V hV i).continuous.inner hA.continuous)
  have hJ : Integrable (fun x => χ x ^ 2 * ⟪V x, vectorPartial A i x⟫_ℝ) :=
    weighted_integrable hχ.continuous hc (hV.continuous.inner (vectorPartial_smooth A hA i).continuous)
  have hDχ : Continuous (fun x => partialDerivative χ i x) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hB : Integrable (fun x => χ x * partialDerivative χ i x * ⟪V x, A x⟫_ℝ) := by
    have he : (fun x => χ x * partialDerivative χ i x * ⟪V x, A x⟫_ℝ) =
        fun x => χ x * (partialDerivative χ i x * ⟪V x, A x⟫_ℝ) := by funext x; ring
    rw [he]
    exact (hχ.continuous.mul (hDχ.mul (hV.continuous.inner hA.continuous))).integrable_of_hasCompactSupport
      hc.mul_right
  simp_rw [hl, hr] at hh
  rw [integral_add hI hB, integral_add hJ hB] at hh
  linarith

def mixedReceiver (V : Space → Space) (x : Space) : Space :=
  (curlField V x) 2 • axialCurl V x

theorem mixedReceiver_smooth {V : Space → Space} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (mixedReceiver V) :=
  ((EuclideanSpace.proj 2).contDiff.comp (curlField_smooth hV)).smul (axialCurl_smooth hV)

theorem vectorPartial_mixedReceiver (V : Space → Space) (hV : ContDiff ℝ ∞ V) (x : Space) :
    vectorPartial (mixedReceiver V) 2 x =
      (vectorPartial (curlField V) 2 x) 2 • axialCurl V x +
        (curlField V x) 2 • vectorPartial (axialCurl V) 2 x := by
  have hf : ContDiff ℝ ∞ (fun y => (curlField V y) 2) :=
    (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).contDiff.comp (curlField_smooth hV)
  rw [show mixedReceiver V = (fun y => (curlField V y) 2 • axialCurl V y) from rfl,
    vectorPartial_smul hf (axialCurl_smooth hV)]
  rw [← vectorPartial_apply (curlField V) (curlField_smooth hV) 2 2 x]

def mixedStretching (χ : Space → ℝ) (V : Space → Space) : ℝ :=
  ∫ x, χ x ^ 2 * (curlField V x) 2 * ⟪vectorPartial V 2 x, axialCurl V x⟫_ℝ

def mixedBoundary (χ : Space → ℝ) (V : Space → Space) : ℝ :=
  ∫ x, χ x * partialDerivative χ 2 x * (curlField V x) 2 * ⟪V x, axialCurl V x⟫_ℝ

def mixedBulk (V : Space → Space) (x : Space) : ℝ :=
  (curlField V x) 2 * ⟪swirl V x, vectorPartial (axialCurl V) 2 x⟫_ℝ +
    (vectorPartial (curlField V) 2 x) 2 * ⟪swirl V x, axialCurl V x⟫_ℝ

/-- The Cartesian receiver is exactly the signed radial--axial mixed
term on every meridian, including its axis. No radial division occurs. -/
theorem mixed_point_on_meridian (V : Space → Space) (hV : ContDiff ℝ ∞ V)
    (hrot : ∀ θ x, V (rot θ x) = rot θ (V x)) (R Z : ℝ) :
    let x : Space := !₂[R, 0, Z]
    (curlField V x) 2 * ⟪vectorPartial V 2 x, axialCurl V x⟫_ℝ =
      (fderiv ℝ V x (e 0)) 2 * (curlField V x) 0 * (curlField V x) 2 := by
  let x : Space := !₂[R, 0, Z]
  have hh := axialCurl_on_meridian V hV hrot R Z
  have h0 : (fderiv ℝ V x (e 1)) 2 = 0 := by
    have hz := congrArg (fun a : Space => a 0) hh
    simpa [axialCurl] using hz
  have hc : (curlField V x) 0 = -(fderiv ℝ V x (e 2)) 1 := by
    rw [← curlLinear_fderiv]
    simp [curlLinear_apply, h0]
  change (curlField V x) 2 * ⟪fderiv ℝ V x (e 2), axialCurl V x⟫_ℝ = _
  rw [hh, hc]
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem mixedBulk_smooth {V : Space → Space} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (mixedBulk V) := by
  have hC := curlField_smooth hV
  have hS : ContDiff ℝ ∞ (swirl V) := swirl_contDiff (n := ⊤) hV
  exact (((EuclideanSpace.proj 2).contDiff.comp hC).mul
    (hS.inner ℝ (vectorPartial_smooth _ (axialCurl_smooth hV) 2))).add
      (((EuclideanSpace.proj 2).contDiff.comp (vectorPartial_smooth _ hC 2)).mul
        (hS.inner ℝ (axialCurl_smooth hV)))

/-- Signed physical-volume identity, retaining both bulk derivatives
and the full boundary work. -/
theorem mixed_stretching_ibp (χ : Space → ℝ) (V : Space → Space)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hV : ContDiff ℝ ∞ V)
    (hrot : ∀ θ x, V (rot θ x) = rot θ (V x)) :
    mixedStretching χ V = -(∫ x, χ x ^ 2 * mixedBulk V x) - 2 * mixedBoundary χ V := by
  have hh := weighted_directional_ibp χ V (mixedReceiver V) 2 hχ hc hV (mixedReceiver_smooth hV)
  have hI : (∫ x, χ x ^ 2 * ⟪vectorPartial V 2 x, mixedReceiver V x⟫_ℝ) = mixedStretching χ V := by
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [mixedReceiver, real_inner_smul_right]
    ring
  have hJ (x : Space) : ⟪V x, vectorPartial (mixedReceiver V) 2 x⟫_ℝ = mixedBulk V x := by
    rw [vectorPartial_mixedReceiver V hV]
    simp only [inner_add_right, real_inner_smul_right, (swirl_pairings V hV hrot x).1,
      (swirl_pairings V hV hrot x).2, mixedBulk]
    ring
  have hB : (∫ x, χ x * partialDerivative χ 2 x * ⟪V x, mixedReceiver V x⟫_ℝ) =
      mixedBoundary χ V := by
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [mixedReceiver, real_inner_smul_right]
    ring
  rw [hI, hB] at hh
  simp_rw [hJ] at hh
  exact hh

end Mettapedia.FluidDynamics.NavierStokes.CIVMixedStretchingIBP
