import MettapediaNS.CIVPotentialLift

/-!
# Bounds for the actual lifted drift

The cylindrical first-derivative bounds in CIV control the derivative of
the lifted velocity, including its value on the axis. This module keeps
the full derivative of `(-B X,U)` and its radial coupling. The sufficient
operator bound is stated in the existing product-max norm on `LiftSpace`.
The profile bounds remain hypotheses; this is not an arbitrary-data bound.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVDriftBounds

open CIVPotentialLift
open _root_.NavierStokes.AxisymmetricFields (Profile partialS partialZ)
open scoped ContDiff RealInnerProductSpace

/-- The complete spatial derivative of the same drift as in the lifted
potential-vorticity equation. All radial and axial couplings are retained. -/
theorem fderiv_drift {B U : Profile} (hB : ContDiff ℝ ∞ B) (hU : ContDiff ℝ ∞ U)
    (t : ℝ) (y v : LiftSpace) :
    fderiv ℝ (drift B U t) y v =
      (-(lift (partialS B) t y * ⟪y.1, v.1⟫ + lift (partialZ B) t y * v.2) • y.1 -
          lift B t y • v.1,
        lift (partialS U) t y * ⟪y.1, v.1⟫ + lift (partialZ U) t y * v.2) := by
  have hb := ((lift_slice_smooth hB t).differentiable (by simp) y).hasFDerivAt
  have hu := ((lift_slice_smooth hU t).differentiable (by simp) y).hasFDerivAt
  have hd := (hb.neg.smul (hasFDerivAt_fst (p := y))).prodMk hu
  have he := congrArg (fun A : LiftSpace →L[ℝ] LiftSpace => A v) hd.fderiv
  change fderiv ℝ (fun x : LiftSpace => (-(lift B t x) • x.1, lift U t x)) y v = _
  simpa [drift, ContinuousLinearMap.prod_apply, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    neg_apply, fderiv_lift hB, fderiv_lift hU, lift,
    sub_eq_add_neg, neg_smul, add_comm] using he

/-- The lifted speed has the same product-max bound as the two cylindrical
velocity components. No division by the radius is used at the axis. -/
theorem norm_drift_le {B U : Profile} {t : ℝ} {y : LiftSpace} {M : ℝ}
    (hV : ‖y.1‖ * |lift B t y| ≤ M) (hW : |lift U t y| ≤ M) :
    ‖drift B U t y‖ ≤ M := by
  apply norm_prod_le_iff.mpr
  constructor
  · simpa [drift, norm_smul, Real.norm_eq_abs, mul_comm] using hV
  · simpa [drift, Real.norm_eq_abs] using hW

/-- The radial first-derivative bounds control the weighted profile
derivative, even though the profile derivative alone need not be bounded. -/
theorem radial_profile_bound {b bs r L : ℝ}
    (hb : |b| ≤ L) (hr : |b + r ^ 2 * bs| ≤ L) :
    r ^ 2 * |bs| ≤ 2 * L := by
  calc
    r ^ 2 * |bs| = |(b + r ^ 2 * bs) - b| := by
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (sq_nonneg r)]
    _ ≤ |b + r ^ 2 * bs| + |b| := abs_sub _ _
    _ ≤ L + L := add_le_add hr hb
    _ = 2 * L := by ring

/-- A sufficient uniform derivative bound from the actual cylindrical
first-derivative data. Its constant is independent of the spatial point
and requires neither a lower radius bound nor bounded unweighted `B_s`. -/
theorem norm_fderiv_drift_le {B U : Profile}
    (hB : ContDiff ℝ ∞ B) (hU : ContDiff ℝ ∞ U)
    (t : ℝ) (y : LiftSpace) {L : ℝ} (hL : 0 ≤ L)
    (hb : |lift B t y| ≤ L)
    (hbr : |lift B t y + ‖y.1‖ ^ 2 * lift (partialS B) t y| ≤ L)
    (hbz : ‖y.1‖ * |lift (partialZ B) t y| ≤ L)
    (hur : ‖y.1‖ * |lift (partialS U) t y| ≤ L)
    (huz : |lift (partialZ U) t y| ≤ L) :
    ‖fderiv ℝ (drift B U t) y‖ ≤ 4 * L := by
  have hbs := radial_profile_bound hb hbr
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hs : |lift (partialS B) t y * ⟪y.1, v.1⟫| * ‖y.1‖ ≤
      (2 * L) * ‖v.1‖ := by
    calc
      _ = |lift (partialS B) t y| * |⟪y.1, v.1⟫| * ‖y.1‖ := by rw [abs_mul]
      _ ≤ |lift (partialS B) t y| * (‖y.1‖ * ‖v.1‖) * ‖y.1‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _))
          (norm_nonneg _)
      _ = (‖y.1‖ ^ 2 * |lift (partialS B) t y|) * ‖v.1‖ := by ring
      _ ≤ (2 * L) * ‖v.1‖ := mul_le_mul_of_nonneg_right hbs (norm_nonneg _)
  have hz : |lift (partialZ B) t y * v.2| * ‖y.1‖ ≤ L * ‖v.2‖ := by
    calc
      _ = (‖y.1‖ * |lift (partialZ B) t y|) * ‖v.2‖ := by
        rw [abs_mul, Real.norm_eq_abs]; ring
      _ ≤ L * ‖v.2‖ := mul_le_mul_of_nonneg_right hbz (norm_nonneg _)
  have hu : |lift (partialS U) t y * ⟪y.1, v.1⟫| ≤ L * ‖v.1‖ := by
    calc
      _ = |lift (partialS U) t y| * |⟪y.1, v.1⟫| := abs_mul _ _
      _ ≤ |lift (partialS U) t y| * (‖y.1‖ * ‖v.1‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ = (‖y.1‖ * |lift (partialS U) t y|) * ‖v.1‖ := by ring
      _ ≤ L * ‖v.1‖ := mul_le_mul_of_nonneg_right hur (norm_nonneg _)
  rw [fderiv_drift hB hU]
  apply norm_prod_le_iff.mpr
  constructor
  · calc
      _ ≤ |lift (partialS B) t y * ⟪y.1, v.1⟫ + lift (partialZ B) t y * v.2| * ‖y.1‖ +
          |lift B t y| * ‖v.1‖ := by
        simpa only [norm_smul, Real.norm_eq_abs, abs_neg] using norm_sub_le
          (-(lift (partialS B) t y * ⟪y.1, v.1⟫ + lift (partialZ B) t y * v.2) • y.1)
          (lift B t y • v.1)
      _ ≤ (|lift (partialS B) t y * ⟪y.1, v.1⟫| + |lift (partialZ B) t y * v.2|) * ‖y.1‖ +
          |lift B t y| * ‖v.1‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (abs_add_le _ _) (norm_nonneg _)) le_rfl
      _ ≤ (2 * L) * ‖v.1‖ + L * ‖v.2‖ + L * ‖v.1‖ := by
        rw [add_mul]
        exact add_le_add (add_le_add hs hz) (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
      _ = (3 * L) * ‖v.1‖ + L * ‖v.2‖ := by ring
      _ ≤ (3 * L) * ‖v‖ + L * ‖v‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le v) (by positivity))
          (mul_le_mul_of_nonneg_left (norm_snd_le v) hL)
      _ = (4 * L) * ‖v‖ := by ring
  · rw [Real.norm_eq_abs]
    calc
      _ ≤ |lift (partialS U) t y * ⟪y.1, v.1⟫| + |lift (partialZ U) t y * v.2| := abs_add_le _ _
      _ ≤ L * ‖v.1‖ + L * ‖v.2‖ := by
        apply add_le_add hu
        rw [abs_mul, ← Real.norm_eq_abs v.2]
        exact mul_le_mul_of_nonneg_right huz (norm_nonneg _)
      _ ≤ L * ‖v‖ + L * ‖v‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le v) hL)
          (mul_le_mul_of_nonneg_left (norm_snd_le v) hL)
      _ ≤ (4 * L) * ‖v‖ := by nlinarith [mul_nonneg hL (norm_nonneg v)]

end Mettapedia.FluidDynamics.NavierStokes.CIVDriftBounds
