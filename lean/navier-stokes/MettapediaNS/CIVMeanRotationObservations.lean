import MettapediaNS.CIVLocalMixedStretching

/-!
# Physical rotation laws used by mean stretching

The actual velocity derivative and curl-gradient tensors retain both
rotating indices. The signed stretching and mixed axial observation
are scalar invariants. These laws act on the same physical field.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVMeanRotationObservations

open Set Filter Function MeasureTheory
open SwirlBudget AveragedSwirl CIVAngularMean CIVAngularCurl CIVAngularTensor
open CIVAngularStretching CIVAxialCurl CIVMeridionalReflection CIVMixedStretchingIBP
open EulerSmoothLimit EulerMeanVectorIdentities
open scoped Topology ContDiff InnerProductSpace

theorem curl_equivariant {V : Space → Space} (hV : Differentiable ℝ V)
    (hrot : ∀ θ x, V (rot θ x) = rot θ (V x)) (θ : ℝ) (x : Space) :
    curlField V (rot θ x) = rot θ (curlField V x) := by
  have hD : fderiv ℝ V (rot θ x) =
      (rotCLM θ).comp ((fderiv ℝ V x).comp (rotCLM (-θ))) := by
    ext z : 1
    have hh := fderiv_equivariant hV hrot θ x (rot (-θ) z)
    simpa only [rot_rot, add_neg_cancel, rot_zero, ContinuousLinearMap.comp_apply,
      rotCLM_apply] using hh
  rw [← curlLinear_fderiv, hD]
  simpa only [neg_neg, curlLinear_fderiv] using curlLinear_conjugate (fderiv ℝ V x) (-θ)

/-- The Frobenius energy uses the rotated input basis as well as the
rotated output vector. -/
theorem derivativeSq_equivariant {V : Space → Space} (hV : Differentiable ℝ V)
    (hrot : ∀ θ x, V (rot θ x) = rot θ (V x)) (θ : ℝ) (x : Space) :
    derivativeSq V (rot θ x) = derivativeSq V x := by
  have hh := sum_inner_rot_basis (fderiv ℝ V (rot θ x)) (fderiv ℝ V (rot θ x)) θ
  simp_rw [fderiv_equivariant hV hrot, inner_rot] at hh
  simpa only [frobeniusPair, real_inner_self_eq_norm_sq, derivativeSq] using hh.symm

theorem swirl_equivariant {V : Space → Space}
    (hrot : ∀ θ x, V (rot θ x) = rot θ (V x)) (θ : ℝ) (x : Space) :
    swirl V (rot θ x) = rot θ (swirl V x) := by
  unfold swirl
  rw [hrot, reflected_equivariant hrot]
  have hs (v w : Space) : rot θ (v - w) = rot θ v - rot θ w :=
    (rotCLM θ).map_sub v w
  simp only [rot_smul, hs]

theorem stretching_equivariant {V : Space → Space} (hV : Differentiable ℝ V)
    (hrot : ∀ θ x, V (rot θ x) = rot θ (V x)) (θ : ℝ) (x : Space) :
    ⟪curlField V (rot θ x), fderiv ℝ V (rot θ x) (curlField V (rot θ x))⟫_ℝ =
      ⟪curlField V x, fderiv ℝ V x (curlField V x)⟫_ℝ := by
  rw [curl_equivariant hV hrot, fderiv_equivariant hV hrot, inner_rot]

/-- This is the signed mixed observation integrated over physical
volume, rather than a meridian-plane integral. -/
theorem mixed_point_equivariant {V : Space → Space} (hV : Differentiable ℝ V)
    (hrot : ∀ θ x, V (rot θ x) = rot θ (V x)) (θ : ℝ) (x : Space) :
    (curlField V (rot θ x)) 2 *
        ⟪vectorPartial V 2 (rot θ x), axialCurl V (rot θ x)⟫_ℝ =
      (curlField V x) 2 * ⟪vectorPartial V 2 x, axialCurl V x⟫_ℝ := by
  rw [curl_equivariant hV hrot, axialPartial_equivariant hV hrot,
    axialCurl_equivariant hV hrot, inner_rot]
  simp [rot]

end Mettapedia.FluidDynamics.NavierStokes.CIVMeanRotationObservations
