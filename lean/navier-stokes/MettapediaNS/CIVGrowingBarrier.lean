import MettapediaNS.CIVPartialDiffusion
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The growing spatial barrier

The comparison barrier uses the smooth height `sqrt (1 + norm x ^ 2)`.
It dominates the norm, has directional derivative bounded by the length
of the direction, and has partial Laplacian bounded by the sum of the
squared direction lengths. These are actual derivatives of the barrier,
not regularity assumptions on an abstract profile.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVGrowingBarrier

open CIVPartialDiffusion
open scoped RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E]

def height (x : E) : ℝ := Real.sqrt (1 + ‖x‖ ^ 2)

theorem height_sq (x : E) : height x ^ 2 = 1 + ‖x‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem one_le_height (x : E) : 1 ≤ height x := by
  have hn : 0 ≤ height x := Real.sqrt_nonneg _
  nlinarith [height_sq x, sq_nonneg ‖x‖]

theorem height_pos (x : E) : 0 < height x := lt_of_lt_of_le zero_lt_one (one_le_height x)

theorem norm_le_height (x : E) : ‖x‖ ≤ height x := by
  nlinarith [height_sq x, norm_nonneg x, height_pos x]

variable [InnerProductSpace ℝ E]

theorem height_smooth : ContDiff ℝ ∞ (height : E → ℝ) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun x => by positivity

/-- The height has the actual radial gradient. -/
theorem fderiv_height (x v : E) : fderiv ℝ (height : E → ℝ) x v = ⟪x, v⟫ / height x := by
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add (1 : ℝ)).sqrt
    (by positivity : 1 + ‖x‖ ^ 2 ≠ 0)
  have he := congrArg (fun L : E →L[ℝ] ℝ => L v) h.fderiv
  simpa [height, smul_smul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using! he

theorem abs_fderiv_height_le (x v : E) : |fderiv ℝ (height : E → ℝ) x v| ≤ ‖v‖ := by
  rw [fderiv_height, abs_div, abs_of_pos (height_pos x)]
  apply (div_le_iff₀ (height_pos x)).mpr
  calc
    |⟪x, v⟫| ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
    _ ≤ height x * ‖v‖ := mul_le_mul_of_nonneg_right (norm_le_height x) (norm_nonneg v)
    _ = ‖v‖ * height x := mul_comm _ _

/-- The directional Hessian is computed before estimating its sign. -/
theorem second_directional_height (x v : E) :
    directional v (directional v (height : E → ℝ)) x =
      ‖v‖ ^ 2 / height x - ⟪x, v⟫ ^ 2 / height x ^ 3 := by
  have he : directional v (height : E → ℝ) = fun y => ⟪v, y⟫ / height y := by
    funext y
    rw [directional, fderiv_height, real_inner_comm]
  rw [he]
  unfold directional
  have hnum : HasFDerivAt (fun y : E => ⟪v, y⟫) (innerSL ℝ v) x :=
    (innerSL ℝ v).hasFDerivAt
  have hinv := (hasDerivAt_inv (ne_of_gt (height_pos x))).comp_hasFDerivAt x
    (height_smooth.differentiable (by simp) |>.differentiableAt.hasFDerivAt)
  have h := hnum.mul hinv
  have hh := congrArg (fun L : E →L[ℝ] ℝ => L v) h.fderiv
  simp only [Function.comp_def, add_apply,
    smul_apply, smul_eq_mul, innerSL_apply_apply,
    real_inner_self_eq_norm_sq] at hh
  rw [fderiv_height] at hh
  simp only [real_inner_comm v x] at hh
  simp only [div_eq_mul_inv] at hh ⊢
  convert! hh using 1
  rw [real_inner_comm x v]
  field_simp [ne_of_gt (height_pos x)]
  ring

theorem second_directional_height_le (x v : E) :
    directional v (directional v (height : E → ℝ)) x ≤ ‖v‖ ^ 2 := by
  rw [second_directional_height]
  have hn : 0 ≤ ⟪x, v⟫ ^ 2 / height x ^ 3 :=
    div_nonneg (sq_nonneg _) (pow_nonneg (height_pos x).le _)
  have hh : ‖v‖ ^ 2 / height x ≤ ‖v‖ ^ 2 :=
    (div_le_iff₀ (height_pos x)).mpr <| by
      nlinarith [mul_le_mul_of_nonneg_left (one_le_height x) (sq_nonneg ‖v‖)]
  linarith

/-- Diffusion in the chosen directions costs at most their squared
lengths; unit coordinate directions therefore give the usual dimension. -/
theorem partialLaplacian_height_le {n : ℕ} (V : Fin n → E) (x : E) :
    partialLaplacian V (height : E → ℝ) x ≤ ∑ j, ‖V j‖ ^ 2 := by
  exact Finset.sum_le_sum fun j _ => second_directional_height_le x (V j)

/-- The prescribed linear time speed makes the growing height a
supersolution of the partially diffusive transport equation. -/
theorem height_supersolution {n : ℕ} (V : Fin n → E) {B : E → E} {L K : ℝ}
    (hB : ∀ x, ‖B x‖ ≤ L) (hK : L + ∑ j, ‖V j‖ ^ 2 ≤ K) (x : E) :
    0 ≤ K + fderiv ℝ (height : E → ℝ) x (B x) -
      partialLaplacian V (height : E → ℝ) x := by
  have hfirst := (abs_fderiv_height_le x (B x)).trans (hB x)
  have hsecond := partialLaplacian_height_le V x
  linarith [(abs_le.mp hfirst).1]

end Mettapedia.FluidDynamics.NavierStokes.CIVGrowingBarrier
