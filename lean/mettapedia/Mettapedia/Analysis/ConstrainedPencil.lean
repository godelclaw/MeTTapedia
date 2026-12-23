import Mettapedia.Analysis.LogDetVariation
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Fourth coefficient of a constrained log determinant

The bordered determinant retains the constraint itself. A cubic defect
in the intertwining identity for the constraint columns produces a
fourth-order trace correction, including both inverse derivatives.
-/

set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
namespace Mettapedia.Analysis.LogDetVariation

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

lemma pencil_inverse_limit (A B : Mat ι) :
    Tendsto (fun t => (pencil A B t)⁻¹) (𝓝 0) (𝓝 1) := by
  simpa using! inverse_at_one.tendsto.comp (pencil_limit A B)

omit [Fintype κ] [DecidableEq κ] in
lemma vary_row (A B : Mat ι) (Q R : Matrix κ ι ℝ) (t : ℝ)
    (hu : (pencil A B t).det ≠ 0) :
    (Q + t • R) * (pencil A B t)⁻¹ =
      Q + t • ((R - Q * (A + t • B)) * (pencil A B t)⁻¹) := by
  have he : Q + t • R = Q * pencil A B t + t • (R - Q * (A + t • B)) := by
    simp only [pencil, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
    module
  rw [he, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu), Matrix.mul_one]

section Constraint

variable (A B : Mat ι) (C D : Mat κ)
  (Q R : Matrix κ ι ℝ) (E : Matrix ι κ ℝ)

def amplitude (t : ℝ) :=
  (Q + t • R) * (pencil A B t)⁻¹ * E * (pencil C D t)⁻¹

def correction := trace ((R - Q * A) * E - Q * E * C)

theorem amplitude_deriv :
    HasDerivAt (amplitude A B C D Q R E) ((R - Q * A) * E - Q * E * C) 0 := by
  let W := fun t => (R - Q * (A + t • B)) * (pencil A B t)⁻¹ * E
  let Z := fun t => (W t - Q * E * (C + t • D)) * (pencil C D t)⁻¹
  have he : ∀ᶠ t in 𝓝 0, amplitude A B C D Q R E t = Q * E + t • Z t := by
    filter_upwards [pencil_unit A B, pencil_unit C D] with t hu hv
    rw [amplitude, vary_row A B Q R t hu, Matrix.add_mul, Matrix.smul_mul]
    exact vary_row C D (Q * E) (W t) t hv
  have hw : Tendsto W (𝓝 0) (𝓝 ((R - Q * A) * E)) := by
    have hc : Continuous (fun t : ℝ => R - Q * (A + t • B)) := by fun_prop
    have hm : Continuous (fun z : Matrix κ ι ℝ × Mat ι => z.1 * z.2 * E) := by fun_prop
    simpa [Function.comp_def] using! (hm.tendsto _).comp
      ((hc.tendsto 0).prodMk_nhds (pencil_inverse_limit A B))
  have hc : Continuous (fun t : ℝ => Q * E * (C + t • D)) := by fun_prop
  have hz : Tendsto Z (𝓝 0) (𝓝 ((R - Q * A) * E - Q * E * C)) := by
    simpa using! (hw.sub (hc.tendsto 0)).mul (pencil_inverse_limit C D)
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply (hz.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with t ht hu
  rw [zero_add, hu, he.self_of_nhds, zero_smul, add_zero, add_sub_cancel_left,
    inv_smul_smul₀ (show t ≠ 0 from ht)]

variable (P : ℝ → Matrix ι κ ℝ)

def border (t : ℝ) : Mat (ι ⊕ κ) :=
  fromBlocks (pencil A B t) (P t) (-(Q + t • R)) 0

def constrained (t : ℝ) :=
  1/2 * cost (border A B Q R P t) - cost (pencil C D t)

lemma schur_identity {t : ℝ}
    (hu : (pencil A B t).det ≠ 0) (hv : (pencil C D t).det ≠ 0)
    (hp : (Q + t • R) * P t = pencil C D t)
    (hw : pencil A B t * P t = P t * pencil C D t - t^3 • E) :
    (Q + t • R) * (pencil A B t)⁻¹ * P t = 1 + t^3 • amplitude A B C D Q R E t := by
  have h₁ : (pencil A B t)⁻¹ * (P t * pencil C D t) =
      P t + t^3 • ((pencil A B t)⁻¹ * E) := by
    rw [← sub_eq_iff_eq_add, ← Matrix.mul_smul, ← Matrix.mul_sub, ← hw, ← Matrix.mul_assoc,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hu), Matrix.one_mul]
  have h₂ : (pencil A B t)⁻¹ * P t =
      (P t + t^3 • ((pencil A B t)⁻¹ * E)) * (pencil C D t)⁻¹ := by
    rw [← h₁, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hv),
      Matrix.mul_one]
  rw [Matrix.mul_assoc, h₂, ← Matrix.mul_assoc, Matrix.mul_add, hp, Matrix.mul_smul,
    Matrix.add_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hv), Matrix.smul_mul,
    ← Matrix.mul_assoc]
  rfl

/-- The column `P` may depend on the perturbation. Only its Gram identity
and the exact cubic intertwining defect enter the coefficient. -/
theorem constrained_fourth
    (hp : ∀ t, (Q + t • R) * P t = pencil C D t)
    (hw : ∀ t, pencil A B t * P t = P t * pencil C D t - t^3 • E) :
    HasFourth (constrained A B C D Q R P)
      (1/2 * (traceQuartic A B + correction A C Q R E) - traceQuartic C D) := by
  have hd := amplitude_deriv A B C D Q R E
  have hc := cubic_fourth hd
  refine ((((pencil_fourth A B).add hc).const_mul (1/2)).sub (pencil_fourth C D)).congr ?_
  have hlim : Tendsto (fun t : ℝ => 1 + t^3 • amplitude A B C D Q R E t)
      (𝓝 0) (𝓝 1) := by
    simpa using! (((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).pow 3).smul
      hd.continuousAt.tendsto).const_add (1 : Mat κ)
  have he : Continuous (fun X : Mat κ => X.det) := continuous_id.matrix_det
  have hn := ((he.tendsto 1).comp hlim).eventually (eventually_ne_nhds (show (1 : Mat κ).det ≠ 0 by simp))
  filter_upwards [pencil_unit A B, pencil_unit C D, hn] with t hu hv hh
  simp only [Function.comp_apply] at hh
  let _ : Invertible (pencil A B t) := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr hu)
  simp only [constrained, cost, border, det_fromBlocks₁₁, invOf_eq_nonsing_inv,
    Matrix.neg_mul, zero_sub, neg_neg, schur_identity A B C D Q R E P hu hv (hp t) (hw t),
    Real.log_mul hu hh]

end Constraint

end Mettapedia.Analysis.LogDetVariation
