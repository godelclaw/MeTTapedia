import MettapediaNS.CIVAxisStretchingBound

/-!
# The actual axial-component curl in mixed stretching

The receiver is curl of the axial velocity component times the axial
unit vector. Its value and axial derivative are paid by the same
velocity's first and second Cartesian derivative energies. Commutation
with the true axial derivative uses the symmetric Hessian.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVAxialCurl

open Set Filter Function MeasureTheory Metric
open SwirlBudget AveragedSwirl CIVAngularMean CIVAngularCurl CIVAngularTensor
open CIVSecondDivCurl CIVWeightedAngularTensor
open EulerSmoothLimit EulerMeanVectorIdentities
open _root_.NavierStokes.ProblemStatement (coordinateVector)
open scoped Topology ContDiff InnerProductSpace

def axialProjection : Space →L[ℝ] Space := (EuclideanSpace.proj 2).smulRight (e 2)

@[simp] theorem axialProjection_apply (v : Space) : axialProjection v = v 2 • e 2 := rfl

def axialCurlLinear : (Space →L[ℝ] Space) →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => !₂[(A (e 1)) 2, -(A (e 0)) 2, 0]
      map_add' := by
        intro A B
        ext i
        fin_cases i <;> simp
        ring
      map_smul' := by
        intro c A
        ext i
        fin_cases i <;> simp }

@[simp] theorem axialCurlLinear_apply (A : Space →L[ℝ] Space) :
    axialCurlLinear A = !₂[(A (e 1)) 2, -(A (e 0)) 2, 0] := rfl

def axialCurl (V : Space → Space) (x : Space) : Space := axialCurlLinear (fderiv ℝ V x)

theorem curlLinear_axialProjection (A : Space →L[ℝ] Space) :
    curlLinear (axialProjection.comp A) = axialCurlLinear A := by
  ext i
  fin_cases i <;> simp [curlLinear_apply, axialProjection, e_apply]

/-- The receiver is the existing physical curl, not independent data. -/
theorem axialCurl_eq_curl (V : Space → Space) {x : Space} (hV : DifferentiableAt ℝ V x) :
    axialCurl V x = curlField (fun y => (V y) 2 • e 2) x := by
  have hd : fderiv ℝ (fun y => (V y) 2 • e 2) x = axialProjection.comp (fderiv ℝ V x) :=
    (axialProjection.hasFDerivAt.comp x hV.hasFDerivAt).fderiv
  rw [← curlLinear_fderiv, hd, curlLinear_axialProjection]
  rfl

theorem axialCurl_smooth {V : Space → Space} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (axialCurl V) :=
  axialCurlLinear.contDiff.comp (hV.fderiv_right (m := ∞) (by simp))

theorem axialCurl_component_two (V : Space → Space) (x : Space) : (axialCurl V x) 2 = 0 := by
  simp [axialCurl]

private theorem component_sq_le (v : Space) (i : Fin 3) : (v i) ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)

/-- The actual two axial row entries are included in the same full
Cartesian derivative energy, with coefficient one. -/
theorem norm_axialCurlLinear_sq_le (A : Space →L[ℝ] Space) :
    ‖axialCurlLinear A‖ ^ 2 ≤ ∑ i : Fin 3, ‖A (e i)‖ ^ 2 := by
  have h0 := component_sq_le (A (e 0)) 2
  have h1 := component_sq_le (A (e 1)) 2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [axialCurlLinear_apply]
  simp
  nlinarith [sq_nonneg ‖A (e 2)‖]

theorem norm_axialCurl_sq_le (V : Space → Space) (x : Space) :
    ‖axialCurl V x‖ ^ 2 ≤ derivativeSq V x := norm_axialCurlLinear_sq_le _

/-- Both derivatives are of the same velocity; Schwarz symmetry
identifies the actual derivative of the receiver. -/
theorem vectorPartial_axialCurl (V : Space → Space) (hV : ContDiff ℝ ∞ V)
    (i : Fin 3) (x : Space) :
    vectorPartial (axialCurl V) i x = axialCurl (vectorPartial V i) x := by
  have hdV := ((hV.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have hd : fderiv ℝ (axialCurl V) x = axialCurlLinear.comp (fderiv ℝ (fderiv ℝ V) x) :=
    (axialCurlLinear.hasFDerivAt.comp x hdV).fderiv
  change fderiv ℝ (axialCurl V) x (e i) = _
  rw [hd]
  simp only [ContinuousLinearMap.comp_apply, axialCurl, fderiv_vectorPartial V hV]

theorem norm_vectorPartial_axialCurl_sq_le (V : Space → Space) (hV : ContDiff ℝ ∞ V)
    (i : Fin 3) (x : Space) :
    ‖vectorPartial (axialCurl V) i x‖ ^ 2 ≤ hessianSq V x := by
  rw [vectorPartial_axialCurl V hV]
  exact (norm_axialCurl_sq_le (vectorPartial V i) x).trans
    (Finset.single_le_sum (fun j _ => derivativeSq_nonneg (vectorPartial V j) x) (Finset.mem_univ i))

theorem axialCurlLinear_conjugate (A : Space →L[ℝ] Space) (θ : ℝ) :
    axialCurlLinear ((rotCLM (-θ)).comp (A.comp (rotCLM θ))) =
      rot (-θ) (axialCurlLinear A) := by
  simp only [axialCurlLinear_apply, ContinuousLinearMap.comp_apply, rotCLM_apply]
  rw [rot_e0, rot_e1]
  simp only [map_add, map_smul]
  ext i
  fin_cases i <;> simp [rot]
  ring

theorem axialCurl_equivariant {V : Space → Space} (hV : Differentiable ℝ V)
    (hrot : ∀ θ x, V (rot θ x) = rot θ (V x)) (θ : ℝ) (x : Space) :
    axialCurl V (rot θ x) = rot θ (axialCurl V x) := by
  have hD : fderiv ℝ V (rot θ x) =
      (rotCLM θ).comp ((fderiv ℝ V x).comp (rotCLM (-θ))) := by
    ext a : 1
    have hh := fderiv_equivariant hV hrot θ x (rot (-θ) a)
    simpa only [rot_rot, add_neg_cancel, rot_zero, ContinuousLinearMap.comp_apply,
      rotCLM_apply] using hh
  rw [axialCurl, hD]
  simpa only [neg_neg, axialCurl] using axialCurlLinear_conjugate (fderiv ℝ V x) (-θ)

/-- Axial differentiation retains the actual rotational covariance. -/
theorem axialPartial_equivariant {V : Space → Space} (hV : Differentiable ℝ V)
    (hrot : ∀ θ x, V (rot θ x) = rot θ (V x)) (θ : ℝ) (x : Space) :
    vectorPartial V 2 (rot θ x) = rot θ (vectorPartial V 2 x) := by
  have hh := fderiv_equivariant hV hrot θ x (e 2)
  change fderiv ℝ V (rot θ x) (e 2) = rot θ (fderiv ℝ V x (e 2))
  simpa only [rot_e2] using hh

end Mettapedia.FluidDynamics.NavierStokes.CIVAxialCurl
