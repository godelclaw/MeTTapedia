import MettapediaNS.CIVRawScalarLipschitz
import MettapediaNS.CIVMeridionalRigidity

/-!
# Quantitative meridional rigidity before the source limit

This is a quantitative form of the boundedness and incompressibility
step in Constantin--Ignatova--Vicol, arXiv:2609.20803v2, Section 4.
The smooth prelimit curl and divergence identities bound axial
compression on a finite tube. The price retains an inverse outer radius;
zero potential scalar on one finite tube alone does not exclude affine
compression. Only first and second spatial velocity derivatives enter.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Mettapedia.FluidDynamics.NavierStokes.CIVFiniteRadiusRigidity

open Set Filter Function
open _root_.NavierStokes.AxisymmetricFields (Profile ProfilePoint)
open CIVCirculation CIVComponentRescaling CIVPartialDiffusion CIVRawPotentialVorticity
open CIVRawScalarLipschitz CIVActualMeridianMomentum
open scoped Topology ContDiff

private theorem image_sub_bound {f d : ℝ → ℝ} {a b x y K : ℝ}
    (hd : ∀ z, HasDerivAt f (d z) z)
    (hb : ∀ z ∈ Icc a b, |d z| ≤ K) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f y - f x| ≤ K * |y - x| := by
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hd z).hasDerivWithinAt) (fun z hz => by
      simpa only [Real.norm_eq_abs] using hb z hz) (convex_Icc a b) hx hy

/-- Small radial variation controls the axial derivative difference
using only a bound on the second axial derivative. -/
theorem derivative_bound_of_value_bound {f d dd : ℝ → ℝ} {Z η A K : ℝ}
    (hη : 0 < η) (hK : 0 ≤ K)
    (hd : ∀ z, HasDerivAt f (d z) z) (hdd : ∀ z, HasDerivAt d (dd z) z)
    (hb : ∀ z ∈ Icc Z (Z + η), |f z| ≤ A)
    (hdb : ∀ z ∈ Icc Z (Z + η), |dd z| ≤ 2 * K) :
    |d Z| ≤ 2 * A / η + 2 * K * η := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun z => (hd z).continuousAt)
  obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope f (show Z < Z + η by linarith)
    hc.continuousOn (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
  rw [(hd z).deriv] at he
  have hs : |d z| ≤ 2 * A / η := by
    rw [he, show Z + η - Z = η by ring, abs_div, abs_of_pos hη]
    apply div_le_div_of_nonneg_right _ hη.le
    have hb₁ := hb (Z + η) ⟨by linarith, le_rfl⟩
    have hb₀ := hb Z ⟨le_rfl, by linarith⟩
    exact (abs_sub _ _).trans (by linarith)
  have hv := image_sub_bound hdd hdb (x := Z) (y := z)
    (show Z ∈ Icc Z (Z + η) from ⟨le_rfl, by linarith⟩) ⟨hz.1.le, hz.2.le⟩
  have hdist : |z - Z| ≤ η := by rw [abs_of_nonneg (by linarith [hz.1])]; linarith [hz.2]
  have hvar : |d Z - d z| ≤ 2 * K * η := by
    rw [abs_sub_comm]
    exact hv.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
  calc
    |d Z| = |(d Z - d z) + d z| := by congr 1; ring
    _ ≤ |d Z - d z| + |d z| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- A short axis interval uses the original derivative bound; the
remaining interval uses the small potential-scalar price. -/
theorem radial_value_bound {f d : ℝ → ℝ} {ρ L K H : ℝ}
    (hρ : 0 < ρ) (hρL : ρ ≤ L) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hd : ∀ R, HasDerivAt f (d R) R)
    (hb : ∀ R ∈ Icc 0 L, |d R| ≤ K)
    (hs : ∀ R ∈ Icc ρ L, |d R| ≤ H) :
    ∀ R ∈ Icc 0 L, |f R - f 0| ≤ K * ρ + H * L := by
  intro R hR
  have hL : 0 ≤ L := hρ.le.trans hρL
  have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL⟩
  have hlow := image_sub_bound hd hb h0 (show ρ ∈ Icc 0 L from ⟨hρ.le, hρL⟩)
  simp only [sub_zero, abs_of_pos hρ] at hlow
  by_cases hRρ : R ≤ ρ
  · have hv := image_sub_bound hd hb h0 hR
    simp only [sub_zero, abs_of_nonneg hR.1] at hv
    exact hv.trans ((mul_le_mul_of_nonneg_left hRρ hK).trans
      (le_add_of_nonneg_right (mul_nonneg hH hL)))
  · have hhigh := image_sub_bound hd hs
      (show ρ ∈ Icc ρ L from ⟨le_rfl, hρL⟩) ⟨(not_le.mp hRρ).le, hR.2⟩
    have hdR : |R - ρ| ≤ L := by
      rw [abs_of_nonneg (by linarith [not_le.mp hRρ])]
      linarith [hR.2]
    have hv := hhigh.trans (mul_le_mul_of_nonneg_left hdR hH)
    calc
      |f R - f 0| = |(f R - f ρ) + (f ρ - f 0)| := by congr 1; ring
      _ ≤ |f R - f ρ| + |f ρ - f 0| := abs_add_le _ _
      _ ≤ _ := by linarith

/-- Bounded radial velocity pays the radius-independent part of the
axial derivative. The inverse-radius term is essential. -/
theorem compression_bound_of_radial_variation {V D : ℝ → ℝ} {L K e : ℝ}
    (hL : 0 < L) (he : 0 ≤ e) (hV : Continuous V)
    (hdiv : ∀ R ∈ Ioo 0 L, HasDerivAt (fun r => r * V r) (-R * D R) R)
    (hbound : |V L| ≤ K) (hvar : ∀ R ∈ Icc 0 L, |D R - D 0| ≤ e) :
    ∀ R ∈ Icc 0 L, |D R| ≤ 2 * K / L + 3 * e := by
  let c := D 0
  let F := fun R : ℝ => R * V R + c / 2 * R ^ 2
  have hcont : Continuous F := by dsimp [F]; fun_prop
  have hd (R : ℝ) (hR : R ∈ Ioo 0 L) : HasDerivAt F (R * (c - D R)) R := by
    have hh : HasDerivAt F (-R * D R + (c / 2) * (2 * R)) R := by
      simpa [F] using! (hdiv R hR).add (((hasDerivAt_id R).pow 2).const_mul (c / 2))
    convert hh using 1
    ring
  obtain ⟨R, hR, hs⟩ := exists_deriv_eq_slope F hL hcont.continuousOn
    (fun R hR => (hd R hR).differentiableAt.differentiableWithinAt)
  rw [(hd R hR).deriv] at hs
  have hder : |R * (c - D R)| ≤ L * e := by
    rw [abs_mul, abs_of_pos hR.1, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left (hvar R ⟨hR.1.le, hR.2.le⟩) hR.1.le).trans
      (mul_le_mul_of_nonneg_right hR.2.le he)
  have hFL : |F L| ≤ L ^ 2 * e := by
    rw [hs, show F 0 = 0 by simp [F], sub_zero, sub_zero, abs_div, abs_of_pos hL] at hder
    have hh := (div_le_iff₀ hL).mp hder
    nlinarith
  have hnum : |c| / 2 * L ^ 2 ≤ L ^ 2 * e + L * K := by
    have hh := abs_sub (F L) (L * V L)
    have hid : F L - L * V L = c / 2 * L ^ 2 := by dsimp [F]; ring
    rw [hid, abs_mul, abs_div, abs_of_nonneg (sq_nonneg L), abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_mul, abs_of_pos hL] at hh
    nlinarith [mul_le_mul_of_nonneg_left hbound hL.le]
  have hc : |c| ≤ 2 * K / L + 2 * e := by
    have hn : |c| * L ^ 2 ≤ 2 * L ^ 2 * e + 2 * L * K := by nlinarith [hnum]
    calc
      |c| = (|c| * L ^ 2) / L ^ 2 := by field_simp
      _ ≤ (2 * L ^ 2 * e + 2 * L * K) / L ^ 2 :=
        div_le_div_of_nonneg_right hn (sq_nonneg L)
      _ = _ := by field_simp; ring
  intro R hR
  calc
    |D R| = |(D R - c) + c| := by congr 1; ring
    _ ≤ |D R - c| + |c| := abs_add_le _ _
    _ ≤ _ := by linarith [hvar R hR]

/-- The genuine smooth curl and divergence give a quantitative
compression bound without choosing a velocity or derivative limit. -/
theorem finite_radius_compression_bound {V W : Profile}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    {t Z L ρ η δ K Q : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (hρL : ρ ≤ L)
    (hη : 0 < η) (hK : 0 ≤ K) (hQ : 0 ≤ Q)
    (hjet : ∀ R ∈ Icc 0 L, ∀ z ∈ Icc Z (Z + η),
      |V (t, (R, z))| ≤ K ∧ |directional (spaceDirection 0) W (t, (R, z))| ≤ K ∧
      |directional (spaceDirection 1) V (t, (R, z))| ≤ K ∧
      |directional (spaceDirection 1) (directional (spaceDirection 1) W) (t, (R, z))| ≤ K)
    (hq : ∀ R ∈ Icc ρ L, ∀ z ∈ Icc Z (Z + η), |scalar δ V W (t, (R, z))| ≤ Q)
    (hdiv : ∀ R ∈ Ioo 0 L, meridianDivergence V W (t, (R, Z)) = 0) :
    ∀ R ∈ Icc 0 L, |directional (spaceDirection 1) W (t, (R, Z))| ≤
      2 * K / L + 3 * (2 * (K * ρ + (δ ^ 2 * K + L * Q) * L) / η + 2 * K * η) := by
  let A := K * ρ + (δ ^ 2 * K + L * Q) * L
  let e := 2 * A / η + 2 * K * η
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have he : 0 ≤ e := by dsimp [e]; positivity
  have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hvalue (z : ℝ) (hz : z ∈ Icc Z (Z + η)) :
      ∀ R ∈ Icc 0 L, |W (t, (R, z)) - W (t, (0, z))| ≤ A := by
    apply radial_value_bound hρ hρL hK (show 0 ≤ δ ^ 2 * K + L * Q by positivity)
      (fun R => radial_hasDerivAt hW t R z)
      (fun R hR => (hjet R hR z hz).2.1)
    intro R hR
    have hp : 0 < R := hρ.trans_le hR.1
    have hid : directional (spaceDirection 0) W (t, (R, z)) =
        δ ^ 2 * directional (spaceDirection 1) V (t, (R, z)) - R * scalar δ V W (t, (R, z)) := by
      simp only [scalar, CIVSwirlAxisBound.axisQuotient, hp.ne', ite_false, numerator]
      field_simp
      ring
    rw [hid]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg δ), abs_of_pos hp]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hjet R ⟨hp.le, hR.2⟩ z hz).2.2.1 (sq_nonneg δ))
      ((mul_le_mul_of_nonneg_left (hq R hR z hz) hp.le).trans
        (mul_le_mul_of_nonneg_right hR.2 hQ))
  have hvar (R : ℝ) (hR : R ∈ Icc 0 L) :
      |directional (spaceDirection 1) W (t, (R, Z)) -
        directional (spaceDirection 1) W (t, (0, Z))| ≤ e := by
    apply derivative_bound_of_value_bound hη hK
      (fun z => (axial_hasDerivAt hW t R z).sub (axial_hasDerivAt hW t 0 z))
      (fun z => (axial_hasDerivAt (directional_smooth hW _) t R z).sub
        (axial_hasDerivAt (directional_smooth hW _) t 0 z))
      (fun z hz => hvalue z hz R hR)
    intro z hz
    exact (abs_sub _ _).trans (by linarith [(hjet R hR z hz).2.2.2, (hjet 0 h0 z hz).2.2.2])
  have hVc : Continuous (fun R : ℝ => V (t, (R, Z))) :=
    hV.continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  apply compression_bound_of_radial_variation hL he hVc _
    (hjet L ⟨hL.le, le_rfl⟩ Z ⟨le_rfl, by linarith⟩).1 hvar
  intro R hR
  have hd : HasDerivAt (fun r => r * V (t, (r, Z)))
      (V (t, (R, Z)) + R * directional (spaceDirection 0) V (t, (R, Z))) R := by
    simpa only [Function.id_def, one_mul] using!
      (hasDerivAt_id R).mul (radial_hasDerivAt hV t R Z)
  have hc := hdiv R hR
  dsimp only [meridianDivergence] at hc
  field_simp [hR.1.ne'] at hc
  convert hd using 1
  nlinarith [hc]

/-- Actual incompressibility recovers both radial compression terms
from axial compression. Continuity supplies the axis and outer trace. -/
theorem radial_compression_bound {V B W : Profile}
    (hV : ContDiff ℝ ∞ V) (hB : ContDiff ℝ ∞ B)
    {t Z L e : ℝ} (hL : 0 < L) (he : 0 ≤ e)
    (hrel : ∀ R ∈ Icc 0 L, V (t, (R, Z)) = -R * B (t, (R, Z)))
    (hdiv : ∀ R ∈ Ioo 0 L, meridianDivergence V W (t, (R, Z)) = 0)
    (haxial : ∀ R ∈ Icc 0 L, |directional (spaceDirection 1) W (t, (R, Z))| ≤ e) :
    ∀ R ∈ Icc 0 L, |B (t, (R, Z))| ≤ e ∧
      |directional (spaceDirection 0) V (t, (R, Z))| ≤ 2 * e := by
  let F := fun R : ℝ => R * V (t, (R, Z))
  have hcV : Continuous (fun R : ℝ => V (t, (R, Z))) :=
    hV.continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hcF : Continuous F := continuous_id.mul hcV
  have hflux (R : ℝ) (hR : R ∈ Ioo 0 L) :
      HasDerivAt F (-R * directional (spaceDirection 1) W (t, (R, Z))) R := by
    have hd : HasDerivAt F
        (V (t, (R, Z)) + R * directional (spaceDirection 0) V (t, (R, Z))) R := by
      simpa only [F, Function.id_def, one_mul] using!
        (hasDerivAt_id R).mul (radial_hasDerivAt hV t R Z)
    have hh := hdiv R hR
    dsimp only [meridianDivergence] at hh
    field_simp [hR.1.ne'] at hh
    convert hd using 1
    nlinarith [hh]
  have hbpos (R : ℝ) (hR : R ∈ Ioo 0 L) :
      |B (t, (R, Z))| ≤ e ∧ |directional (spaceDirection 0) V (t, (R, Z))| ≤ 2 * e := by
    obtain ⟨s, hs, hmean⟩ := exists_deriv_eq_slope F hR.1 hcF.continuousOn
      (fun s hs => (hflux s ⟨hs.1, hs.2.trans hR.2⟩).differentiableAt.differentiableWithinAt)
    rw [(hflux s ⟨hs.1, hs.2.trans hR.2⟩).deriv] at hmean
    have hder : |-s * directional (spaceDirection 1) W (t, (s, Z))| ≤ R * e := by
      simp only [abs_mul, abs_neg, abs_of_pos hs.1]
      exact (mul_le_mul_of_nonneg_left (haxial s ⟨hs.1.le, hs.2.le.trans hR.2.le⟩) hs.1.le).trans
        (mul_le_mul_of_nonneg_right hs.2.le he)
    rw [hmean, show F 0 = 0 by simp [F], sub_zero, sub_zero, abs_div, abs_of_pos hR.1] at hder
    have hnum : |F R| ≤ R ^ 2 * e := by
      have hh := (div_le_iff₀ hR.1).mp hder
      nlinarith
    have hid : |F R| = R ^ 2 * |B (t, (R, Z))| := by
      dsimp [F]
      simp only [hrel R ⟨hR.1.le, hR.2.le⟩, abs_mul, abs_neg, abs_of_pos hR.1]
      ring
    have hbr : |B (t, (R, Z))| ≤ e := by
      rw [hid] at hnum
      exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hR.1)).mp hnum
    have hvq : V (t, (R, Z)) / R = -B (t, (R, Z)) := by
      apply (div_eq_iff hR.1.ne').mpr
      rw [hrel R ⟨hR.1.le, hR.2.le⟩]
      ring
    have hh := hdiv R hR
    dsimp only [meridianDivergence] at hh
    rw [hvq] at hh
    have hd : directional (spaceDirection 0) V (t, (R, Z)) =
        B (t, (R, Z)) - directional (spaceDirection 1) W (t, (R, Z)) := by linarith
    refine ⟨hbr, ?_⟩
    rw [hd]
    exact (abs_sub _ _).trans (by linarith [haxial R ⟨hR.1.le, hR.2.le⟩])
  have hcB : Continuous (fun R : ℝ => B (t, (R, Z))) :=
    hB.continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hcD : Continuous (fun R : ℝ => directional (spaceDirection 0) V (t, (R, Z))) :=
    (directional_smooth hV _).continuous.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hclosedB := closure_minimal (fun R hR => (hbpos R hR).1)
    (isClosed_le hcB.abs continuous_const)
  have hclosedD := closure_minimal (fun R hR => (hbpos R hR).2)
    (isClosed_le hcD.abs continuous_const)
  rw [closure_Ioo hL.ne] at hclosedB hclosedD
  exact fun R hR => ⟨hclosedB hR, hclosedD hR⟩

end Mettapedia.FluidDynamics.NavierStokes.CIVFiniteRadiusRigidity
