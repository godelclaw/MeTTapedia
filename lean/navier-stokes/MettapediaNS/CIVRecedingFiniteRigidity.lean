import MettapediaNS.CIVFiniteRadiusRigidity

/-!
# Quantitative receding meridional rigidity before the limit

Bounded radial velocity gives a small radial derivative at a mean-value
point of a long fixed interval. Incompressibility and the true curvature
correction control axial compression there. Small radial variation of
the axial component and its original axial C2 bound transfer that control
to the whole interval. Every interval and increment precedes the limit.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVRecedingFiniteRigidity

open Set Filter Function
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open CIVCirculation CIVComponentRescaling CIVPartialDiffusion CIVRawScalarLipschitz
open CIVFiniteRadiusRigidity
open scoped Topology ContDiff

/-- Bounded endpoint velocities and a bounded divergence correction
pay axial compression at a mean-value point; controlled variation then
pays it everywhere on the same finite interval. -/
theorem compression_bound_of_variation {V D B : ℝ → ℝ} {R K A e : ℝ}
    (hR : 0 < R) (hV : Continuous V)
    (hd : ∀ x ∈ Ioo (-R) R, HasDerivAt V (-D x - B x) x)
    (hVm : |V (-R)| ≤ K) (hVp : |V R| ≤ K)
    (hB : ∀ x ∈ Icc (-R) R, |B x| ≤ A)
    (hvar : ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, |D x - D y| ≤ e) :
    ∀ x ∈ Icc (-R) R, |D x| ≤ K / R + A + e := by
  obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope V (show -R < R by linarith)
    hV.continuousOn (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
  rw [(hd y hy).deriv] at he
  have hs : |-D y - B y| ≤ K / R := by
    rw [he, abs_div, abs_of_pos (show 0 < R - -R by linarith)]
    calc
      _ ≤ (2 * K) / (R - -R) := div_le_div_of_nonneg_right
        ((abs_sub _ _).trans (by linarith only [hVp, hVm])) (by linarith)
      _ = _ := by field_simp; ring
  have hb := hB y ⟨hy.1.le, hy.2.le⟩
  have hDy : |D y| ≤ K / R + A := by
    have hh := abs_sub (-(-D y - B y)) (B y)
    rw [abs_neg] at hh
    have heq : -(-D y - B y) - B y = D y := by ring
    rw [heq] at hh
    linarith only [hh, hs, hb]
  intro x hx
  have hv := hvar x hx y ⟨hy.1.le, hy.2.le⟩
  have hh := abs_add_le (D x - D y) (D y)
  rw [sub_add_cancel] at hh
  linarith only [hh, hv, hDy]

/-- The actual C2 field supplies a quantitative compression bound in
the translated plane. Its inverse-radius price retains the real
curvature term; no flat divergence is assumed before taking the limit. -/
theorem finite_receding_compression_bound {V W : Profile}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) {t Z R η a K H : ℝ}
    (hR : 0 < R) (hη : 0 < η) (hK : 0 ≤ K) (hH : 0 ≤ H) (hgap : 0 < a - R)
    (hjet : ∀ r ∈ Icc (-R) R, ∀ z ∈ Icc Z (Z + η),
      |V (t, (r, z))| ≤ K ∧ |directional (spaceDirection 0) W (t, (r, z))| ≤ H ∧
      |directional (spaceDirection 1) (directional (spaceDirection 1) W) (t, (r, z))| ≤ K)
    (hdiv : ∀ r ∈ Ioo (-R) R,
      directional (spaceDirection 0) V (t, (r, Z)) +
        directional (spaceDirection 1) W (t, (r, Z)) = -V (t, (r, Z)) / (r + a)) :
    ∀ r ∈ Icc (-R) R, |directional (spaceDirection 1) W (t, (r, Z))| ≤
      K / R + K / (a - R) + (4 * R * H / η + 2 * K * η) := by
  have hvar (r : ℝ) (hr : r ∈ Icc (-R) R) (s : ℝ) (hs : s ∈ Icc (-R) R) :
      |directional (spaceDirection 1) W (t, (r, Z)) -
        directional (spaceDirection 1) W (t, (s, Z))| ≤ 4 * R * H / η + 2 * K * η := by
    have hv (z : ℝ) (hz : z ∈ Icc Z (Z + η)) :
        |W (t, (r, z)) - W (t, (s, z))| ≤ H * |r - s| :=
      image_sub_bound (fun y => radial_hasDerivAt hW t y z)
        (fun y hy => (hjet y hy z hz).2.1) hs hr
    have hD := derivative_bound_of_value_bound hη hK
      (fun z => (axial_hasDerivAt hW t r z).sub (axial_hasDerivAt hW t s z))
      (fun z => (axial_hasDerivAt (directional_smooth hW _) t r z).sub
        (axial_hasDerivAt (directional_smooth hW _) t s z)) hv (by
        intro z hz
        exact (abs_sub _ _).trans (by linarith only [(hjet r hr z hz).2.2, (hjet s hs z hz).2.2]))
    have hdist : |r - s| ≤ 2 * R := abs_le.mpr ⟨by linarith [hr.1, hs.2], by linarith [hr.2, hs.1]⟩
    have hm : 2 * (H * |r - s|) ≤ 4 * R * H := by
      nlinarith only [mul_le_mul_of_nonneg_left hdist hH]
    linarith only [hD, div_le_div_of_nonneg_right hm hη.le]
  have hVc : Continuous (fun r : ℝ => V (t, (r, Z))) :=
    hV.continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  apply compression_bound_of_variation (D := fun r => directional (spaceDirection 1) W (t, (r, Z)))
    (B := fun r => V (t, (r, Z)) / (r + a)) hR hVc ?_
    (hjet (-R) ⟨le_rfl, by linarith⟩ Z ⟨le_rfl, by linarith⟩).1
    (hjet R ⟨by linarith, le_rfl⟩ Z ⟨le_rfl, by linarith⟩).1 ?_ hvar
  · intro r hr
    have hh := hdiv r hr
    rw [neg_div] at hh
    have hd : HasDerivAt (fun r => V (t, (r, Z)))
        (directional (spaceDirection 0) V (t, (r, Z))) r := radial_hasDerivAt hV t r Z
    rw [show directional (spaceDirection 0) V (t, (r, Z)) =
      -directional (spaceDirection 1) W (t, (r, Z)) - V (t, (r, Z)) / (r + a) by
        linarith only [hh]] at hd
    exact hd
  · intro r hr
    have hp : 0 < r + a := by linarith [hr.1]
    rw [abs_div, abs_of_pos hp]
    apply (div_le_div_of_nonneg_right
      (hjet r hr Z ⟨le_rfl, by linarith⟩).1 hp.le).trans
    apply div_le_div_of_nonneg_left hK hgap
    linarith [hr.1]

end Mettapedia.FluidDynamics.NavierStokes.CIVRecedingFiniteRigidity
