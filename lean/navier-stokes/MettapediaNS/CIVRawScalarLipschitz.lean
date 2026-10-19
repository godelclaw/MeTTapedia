-- Copyright (c) 2026 Scott Armstrong and Vlad Vicol.
-- Released under Apache 2.0 license; see ../licenses/CIVAxisymmetric-LICENSE.
import MettapediaNS.CIVActualLiftBounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Spatial Lipschitz control of the actual scalar away from the axis

Adapted from the quotient estimates and coordinate-edge argument in
Armstrong--Vicol, CIV/Zoom/OmegaLipschitz.lean at revision
https://github.com/scottnarmstrong/CIVAxisymmetric/blob/9f539dc7bf7ddd414d3ef81df539e1bef229f681/CIV/Zoom/OmegaLipschitz.lean

Modifications: time-first signed-radius profiles, actual directional
derivatives, both mixed second-derivative orders, an arbitrary fixed
negative-time strip, and the Euclidean four-dimensional radial lift.
The scalar remains (delta^2 V_Z-W_R)/R. Only first and second velocity
derivatives enter its first spatial derivative bounds. No assertion of
a uniform scalar gradient at the axis is made.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRawScalarLipschitz

open Set Filter Function MeasureTheory Metric
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open CIVCirculation CIVComponentRescaling CIVPartialDiffusion CIVRawPotentialVorticity
open CIVRawScalarSources CIVSwirlAxisBound CIVPotentialLift
open scoped Topology ContDiff NNReal

private abbrev dr : ProfilePoint := spaceDirection 0
private abbrev dz : ProfilePoint := spaceDirection 1

theorem radial_hasDerivAt {f : Profile} (hf : ContDiff ℝ ∞ f) (t R Z : ℝ) :
    HasDerivAt (fun r => f (t, (r, Z))) (directional dr f (t, (R, Z))) R := by
  have hm : HasDerivAt (fun r : ℝ => (t, (r, Z))) dr R :=
    (hasDerivAt_const R t).prodMk ((hasDerivAt_id R).prodMk (hasDerivAt_const R Z))
  exact (hf.differentiable (by simp) (t, (R, Z))).hasFDerivAt.comp_hasDerivAt R hm

theorem axial_hasDerivAt {f : Profile} (hf : ContDiff ℝ ∞ f) (t R Z : ℝ) :
    HasDerivAt (fun z => f (t, (R, z))) (directional dz f (t, (R, Z))) Z := by
  have hm : HasDerivAt (fun z : ℝ => (t, (R, z))) dz Z :=
    (hasDerivAt_const Z t).prodMk ((hasDerivAt_const Z R).prodMk (hasDerivAt_id Z))
  exact (hf.differentiable (by simp) (t, (R, Z))).hasFDerivAt.comp_hasDerivAt Z hm

theorem directional_numerator {V W : Profile} (hV : ContDiff ℝ ∞ V)
    (hW : ContDiff ℝ ∞ W) (δ : ℝ) (j : Fin 2) (p : ProfilePoint) :
    directional (spaceDirection j) (numerator δ V W) p =
      δ ^ 2 * directional (spaceDirection j) (directional dz V) p -
        directional (spaceDirection j) (directional dr W) p := by
  have hd := (((directional_smooth hV dz).differentiable (by simp) p).hasFDerivAt.const_mul
    (δ ^ 2)).sub ((directional_smooth hW dr).differentiable (by simp) p).hasFDerivAt
  change HasFDerivAt (numerator δ V W) _ p at hd
  rw [directional, hd.fderiv]
  simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul, directional]

theorem scalar_radial_hasDerivAt {V W : Profile} (hV : ContDiff ℝ ∞ V)
    (hW : ContDiff ℝ ∞ W) (δ t R Z : ℝ) (hR : R ≠ 0) :
    HasDerivAt (fun r => scalar δ V W (t, (r, Z)))
      ((directional dr (numerator δ V W) (t, (R, Z)) * R -
        numerator δ V W (t, (R, Z))) / R ^ 2) R := by
  have he : (fun r => scalar δ V W (t, (r, Z))) =ᶠ[𝓝 R]
      fun r => numerator δ V W (t, (r, Z)) / r := by
    filter_upwards [eventually_ne_nhds hR] with r hr
    simp only [scalar, axisQuotient, hr, ite_false]
  have hd := (radial_hasDerivAt (numerator_smooth hV hW δ) t R Z).fun_div (hasDerivAt_id' R) hR
  have hd' : HasDerivAt (fun r => numerator δ V W (t, (r, Z)) / r)
      ((directional dr (numerator δ V W) (t, (R, Z)) * R -
        numerator δ V W (t, (R, Z))) / R ^ 2) R := by
    simpa only [mul_one] using hd
  exact hd'.congr_of_eventuallyEq he

theorem scalar_axial_hasDerivAt {V W : Profile} (hV : ContDiff ℝ ∞ V)
    (hW : ContDiff ℝ ∞ W) (δ t R Z : ℝ) (hR : R ≠ 0) :
    HasDerivAt (fun z => scalar δ V W (t, (R, z)))
      (directional dz (numerator δ V W) (t, (R, Z)) / R) Z := by
  have he : (fun z => scalar δ V W (t, (R, z))) =ᶠ[𝓝 Z]
      fun z => numerator δ V W (t, (R, z)) / R := by
    exact Eventually.of_forall fun z => by simp only [scalar, axisQuotient, hR, ite_false]
  exact ((axial_hasDerivAt (numerator_smooth hV hW δ) t R Z).div_const R).congr_of_eventuallyEq he

private theorem abs_sq_mul_sub_le {δ A B M : ℝ} (hδ : δ ^ 2 ≤ 1)
    (hA : |A| ≤ M) (hB : |B| ≤ M) : |δ ^ 2 * A - B| ≤ 2 * M := by
  have hh := abs_sub (δ ^ 2 * A) B
  rw [abs_mul, abs_of_nonneg (sq_nonneg δ)] at hh
  have hm := mul_le_mul_of_nonneg_right hδ (abs_nonneg A)
  nlinarith only [hh, hm, hA, hB]

private theorem quotient_radial_bound {Nr N R ρ M : ℝ} (hρ : 0 < ρ) (hR : ρ ≤ R)
    (hM : 0 ≤ M) (hNr : |Nr| ≤ 2 * M) (hN : |N| ≤ 2 * M) :
    |(Nr * R - N) / R ^ 2| ≤ 2 * M * (1 / ρ + 1 / ρ ^ 2) := by
  have hRp : 0 < R := hρ.trans_le hR
  have hnum : |Nr * R - N| ≤ 2 * M * R + 2 * M := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hRp]
    exact add_le_add (mul_le_mul_of_nonneg_right hNr hRp.le) hN
  rw [abs_div, abs_of_pos (sq_pos_of_pos hRp)]
  calc
    _ ≤ (2 * M * R + 2 * M) / R ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ = 2 * M / R + 2 * M / R ^ 2 := by field_simp
    _ ≤ 2 * M / ρ + 2 * M / ρ ^ 2 := by gcongr
    _ = _ := by ring

private theorem quotient_axial_bound {Nz R ρ M : ℝ} (hρ : 0 < ρ) (hR : ρ ≤ R)
    (hM : 0 ≤ M) (hNz : |Nz| ≤ 2 * M) : |Nz / R| ≤ 2 * M * (1 / ρ) := by
  rw [abs_div, abs_of_pos (hρ.trans_le hR)]
  calc
    _ ≤ 2 * M / R := div_le_div_of_nonneg_right hNz (hρ.trans_le hR).le
    _ ≤ 2 * M / ρ := by gcongr
    _ = _ := by ring

/-- Integrate the two true coordinate derivatives along the rectangle's
edges. This retains its product-max norm and does not cross the axis. -/
theorem rectangle_lipschitz {Q : Profile} (hQ : ContDiff ℝ ∞ Q)
    {Ra Rb Za Zb t Lr Lz : ℝ} (hLr : 0 ≤ Lr) (hLz : 0 ≤ Lz)
    (hb : ∀ x ∈ Icc Ra Rb ×ˢ Icc Za Zb,
      |directional dr Q (t, x)| ≤ Lr ∧ |directional dz Q (t, x)| ≤ Lz) :
    LipschitzOnWith (Lr + Lz).toNNReal (fun x => Q (t, x)) (Icc Ra Rb ×ˢ Icc Za Zb) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hR : |Q (t, (y.1, x.2)) - Q (t, x)| ≤ Lr * |y.1 - x.1| := by
    have hd (r : ℝ) (_hr : r ∈ Icc Ra Rb) :=
      (radial_hasDerivAt hQ t r x.2).hasDerivWithinAt (s := Icc Ra Rb)
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun r hr => by simpa only [Real.norm_eq_abs] using (hb (r, x.2) ⟨hr, hx.2⟩).1)
      (convex_Icc Ra Rb) hx.1 hy.1
    simpa only [Real.norm_eq_abs] using hh
  have hZ : |Q (t, y) - Q (t, (y.1, x.2))| ≤ Lz * |y.2 - x.2| := by
    have hd (z : ℝ) (_hz : z ∈ Icc Za Zb) :=
      (axial_hasDerivAt hQ t y.1 z).hasDerivWithinAt (s := Icc Za Zb)
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun z hz => by simpa only [Real.norm_eq_abs] using (hb (y.1, z) ⟨hy.1, hz⟩).2)
      (convex_Icc Za Zb) hx.2 hy.2
    simpa only [Real.norm_eq_abs] using hh
  have hdR : |y.1 - x.1| ≤ dist x y := by
    have he : dist x.1 y.1 = |y.1 - x.1| := by rw [Real.dist_eq, abs_sub_comm]
    rw [Prod.dist_eq, ← he]
    exact le_max_left _ _
  have hdZ : |y.2 - x.2| ≤ dist x y := by
    have he : dist x.2 y.2 = |y.2 - x.2| := by rw [Real.dist_eq, abs_sub_comm]
    rw [Prod.dist_eq, ← he]
    exact le_max_right _ _
  have htri := abs_sub_le (Q (t, x)) (Q (t, (y.1, x.2))) (Q (t, y))
  rw [abs_sub_comm (Q (t, x)) (Q (t, (y.1, x.2))),
    abs_sub_comm (Q (t, (y.1, x.2))) (Q (t, y))] at htri
  rw [Real.dist_eq, Real.coe_toNNReal _ (add_nonneg hLr hLz)]
  exact htri.trans ((add_le_add (hR.trans (mul_le_mul_of_nonneg_left hdR hLr))
    (hZ.trans (mul_le_mul_of_nonneg_left hdZ hLz))).trans_eq (by ring))

/-- The actual quotient's spatial Lipschitz constant uses only first
and second velocity derivatives. Smoothness is qualitative for each
representative; no uniform higher derivative enters this bound. -/
theorem scalar_rectangle_lipschitz {V W : Profile} {δ : ℝ} (hV : ContDiff ℝ ∞ V)
    (hW : ContDiff ℝ ∞ W) (hQ : ContDiff ℝ ∞ (scalar δ V W))
    {ρ R Z₀ Z₁ t M : ℝ} (hδ : δ ^ 2 ≤ 1) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hfirst : ∀ x ∈ Icc ρ R ×ˢ Icc Z₀ Z₁, ∀ j : Fin 2,
      |directional (spaceDirection j) V (t, x)| ≤ M ∧
        |directional (spaceDirection j) W (t, x)| ≤ M)
    (hsecond : ∀ x ∈ Icc ρ R ×ˢ Icc Z₀ Z₁, ∀ j k : Fin 2,
      |directional (spaceDirection j) (directional (spaceDirection k) V) (t, x)| ≤ M ∧
        |directional (spaceDirection j) (directional (spaceDirection k) W) (t, x)| ≤ M) :
    LipschitzOnWith (2 * M * (2 / ρ + 1 / ρ ^ 2)).toNNReal
      (fun x => scalar δ V W (t, x)) (Icc ρ R ×ˢ Icc Z₀ Z₁) := by
  have hr0 : 0 ≤ 2 * M * (1 / ρ + 1 / ρ ^ 2) := by positivity
  have hz0 : 0 ≤ 2 * M * (1 / ρ) := by positivity
  have hlip := rectangle_lipschitz hQ hr0 hz0 (by
    intro x hx
    have hR : x.1 ≠ 0 := ne_of_gt (hρ.trans_le hx.1.1)
    have hN : |numerator δ V W (t, x)| ≤ 2 * M :=
      abs_sq_mul_sub_le hδ (hfirst x hx 1).1 (hfirst x hx 0).2
    have hNr : |directional dr (numerator δ V W) (t, x)| ≤ 2 * M := by
      rw [directional_numerator hV hW]
      exact abs_sq_mul_sub_le hδ (hsecond x hx 0 1).1 (hsecond x hx 0 0).2
    have hNz : |directional dz (numerator δ V W) (t, x)| ≤ 2 * M := by
      rw [directional_numerator hV hW]
      exact abs_sq_mul_sub_le hδ (hsecond x hx 1 1).1 (hsecond x hx 1 0).2
    have heR := (radial_hasDerivAt hQ t x.1 x.2).unique (scalar_radial_hasDerivAt hV hW δ t x.1 x.2 hR)
    have heZ := (axial_hasDerivAt hQ t x.1 x.2).unique (scalar_axial_hasDerivAt hV hW δ t x.1 x.2 hR)
    rw [heR, heZ]
    exact ⟨quotient_radial_bound hρ hx.1.1 hM hNr hN, quotient_axial_bound hρ hx.1.1 hM hNz⟩)
  have he : 2 * M * (1 / ρ + 1 / ρ ^ 2) + 2 * M * (1 / ρ) =
      2 * M * (2 / ρ + 1 / ρ ^ 2) := by ring
  simpa only [he] using hlip

/-- The actual radius/axial observation is one-Lipschitz even at zero;
only continuity and the norm triangle inequality are involved. -/
def radiusMap (y : LiftSpace) : Plane := (‖y.1‖, y.2)

theorem radiusMap_lipschitz : LipschitzWith 1 radiusMap := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [radiusMap, Prod.dist_eq, NNReal.coe_one, one_mul]
  apply max_le_max _ le_rfl
  simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using abs_norm_sub_norm_le x.1 y.1

theorem rawLift_lipschitz_of_rectangle {Q : Profile} {t Ra Rb Za Zb : ℝ} {L : ℝ≥0}
    (hQ : LipschitzOnWith L (fun x : Plane => Q (t, x)) (Icc Ra Rb ×ˢ Icc Za Zb)) :
    LipschitzOnWith L (fun y : LiftSpace => rawLift Q (t, y))
      (radiusMap ⁻¹' (Icc Ra Rb ×ˢ Icc Za Zb)) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hh := hQ.dist_le_mul (radiusMap x) hx (radiusMap y) hy
  have hr := radiusMap_lipschitz.dist_le_mul x y
  simp only [NNReal.coe_one, one_mul] at hr
  exact hh.trans (mul_le_mul_of_nonneg_left hr L.coe_nonneg)

end Mettapedia.FluidDynamics.NavierStokes.CIVRawScalarLipschitz
