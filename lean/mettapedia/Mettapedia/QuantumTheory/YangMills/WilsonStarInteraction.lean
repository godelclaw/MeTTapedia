/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonStarSource
import Mettapedia.QuantumTheory.YangMills.WilsonConditionalThird
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedThermalResponse
import Mettapedia.Analysis.DirectionalTaylor

/-!
# The generated interaction of an integrated Wilson link

The exact Haar integral couples all ordered boundary staples. Its leading
pair interaction, classical frustration and entropic correction are kept
explicitly. The normalization is the fixed flat-star partition.

For m > 0 staples, r = |sum q_i|/m and delta = 1-r, the pair action is
P = sum_{i,j} potential(q_j*q_i^{-1})/(2m) = m(1-r^2)/2.
The actual generated log weight is beta*m*delta minus its radial Haar
correction. For beta >= 0 and r >= 1/2 it lies between 0 and 16*delta.

Extracting beta_eff = beta*radialMean(beta*m,1) gives a value remainder
at most (beta*m/2+208)*delta^2. The exact Haar Ward identity yields
|beta_eff-beta+3/(2m)| <= 64/(beta*m^2), for beta > 0. A common filling
with plaquette potentials at most p^2/(2beta), p^2 <= beta, gives the
thermal value bound m*p^4/(8beta)+52*p^4/beta^2. All statements keep the
ordered pair holonomies and the flat normalization.

These are full-Haar single-link statements. They do not identify the
running coupling of an averaged block, bound a fourth-response seminorm,
or compare the coupled normalizers of successive neighboring eliminations.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open Finset MeasureTheory Set
open scoped Classical Quaternion InnerProductSpace Topology ContDiff
namespace Mettapedia.QuantumTheory.YangMills.WilsonStarInteraction
open SU2WilsonBlockPilot SU2WilsonCoordinates SU2WilsonAveragedKernel
open SU2WilsonAveragedClassical SU2WilsonAveragedHessian SU2WilsonAveragedNormalizer
open SU2WilsonAveragedNormalizerHessian WilsonStarActivity WilsonStarSource
open WilsonConditionalThird
variable {ι : Type*} [Fintype ι] [Nonempty ι]

def meanLength (q : ι → SU2) : ℝ := ‖center q‖ / Fintype.card ι
def defect (q : ι → SU2) : ℝ := 1 - meanLength q
def pairAction (q : ι → SU2) : ℝ :=
  (∑ i, ∑ j, SU2WilsonBlockIntegration.potential (q j * (q i)⁻¹)) /
    (2 * Fintype.card ι)
def interaction (β : ℝ) (q : ι → SU2) : ℝ :=
  -Real.log (partition β q (fun _ => 0) 0 / flatPartition (Fintype.card ι) β)
def correction (β : ℝ) (q : ι → SU2) : ℝ :=
  radialRemainder (β * Fintype.card ι) (meanLength q)
def coupling (β : ℝ) (m : ℕ) : ℝ := β * radialMean (β * m) 1

lemma card_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos

omit [Nonempty ι] in
lemma center_norm_le (q : ι → SU2) : ‖center q‖ ≤ Fintype.card ι := by
  calc
    _ ≤ ∑ i, ‖quaternion (q i)‖ := norm_sum_le _ _
    _ = _ := by simp [norm_quaternion]

lemma meanLength_bounds (q : ι → SU2) : 0 ≤ meanLength q ∧ meanLength q ≤ 1 := by
  exact ⟨div_nonneg (norm_nonneg _) (card_pos (ι := ι)).le,
    (div_le_one (card_pos (ι := ι))).mpr (center_norm_le q)⟩

lemma defect_bounds (q : ι → SU2) : 0 ≤ defect q ∧ defect q ≤ 1 := by
  have h := meanLength_bounds q
  unfold defect
  constructor <;> linarith

omit [Nonempty ι] in
lemma pair_sum (q : ι → SU2) :
    (∑ i, ∑ j, SU2WilsonBlockIntegration.potential (q j * (q i)⁻¹)) =
      (Fintype.card ι : ℝ)^2 - ‖center q‖^2 := by
  have he (i j : ι) : SU2WilsonBlockIntegration.potential (q j * (q i)⁻¹) =
      1 - ⟪quaternion (q i), quaternion (q j)⟫_ℝ := by
    have h := pairing_quaternion (q i) (q j)
    unfold pairing at h
    linarith
  simp_rw [he]
  rw [← real_inner_self_eq_norm_sq]
  simp only [WilsonStarSource.center, sum_inner, inner_sum, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, mul_one]
  rw [Finset.sum_comm]
  ring

lemma pairAction_eq (q : ι → SU2) :
    pairAction q = (Fintype.card ι : ℝ) * (1 - meanLength q^2) / 2 := by
  rw [pairAction, pair_sum]
  unfold meanLength
  field_simp [(card_pos (ι := ι)).ne']

lemma pairAction_defect (q : ι → SU2) :
    pairAction q = (Fintype.card ι : ℝ) * defect q -
      (Fintype.card ι : ℝ) * (defect q)^2 / 2 := by
  rw [pairAction_eq]
  unfold defect
  ring

lemma pairAction_nonneg (q : ι → SU2) : 0 ≤ pairAction q := by
  rw [pairAction_eq]
  have h := meanLength_bounds q
  positivity [show 0 ≤ 1 - meanLength q^2 by nlinarith]

lemma frustration_eq (q : ι → SU2) :
    (Fintype.card ι : ℝ) - ‖center q‖ = (Fintype.card ι : ℝ) * defect q := by
  unfold defect meanLength
  field_simp [(card_pos (ι := ι)).ne']

lemma frustration_pair_remainder (q : ι → SU2) :
    (Fintype.card ι : ℝ) - ‖center q‖ - pairAction q =
      (Fintype.card ι : ℝ) * (defect q)^2 / 2 := by
  rw [frustration_eq, pairAction_defect]
  ring

lemma compatible_defect (q : ι → SU2) (v : SU2) {δ : ℝ}
    (h : ∀ i, SU2WilsonBlockIntegration.potential (q i * v⁻¹) ≤ δ) :
    defect q ≤ δ := by
  have hc : (1 - δ) * (Fintype.card ι : ℝ) ≤ ‖center q‖ := by
    apply center_norm_ge q v
    intro i
    rw [pairing_quaternion]
    linarith only [h i]
  have hm : 1 - δ ≤ meanLength q := (le_div_iff₀ (card_pos (ι := ι))).mpr hc
  unfold defect
  linarith

lemma radial_center (β : ℝ) (q : ι → SU2) :
    Z β (center q) = radialZ (β * Fintype.card ι) (meanLength q) := by
  rw [WilsonStarSource.Z_scale, radialZ_scale]
  have he : (β * Fintype.card ι) * meanLength q = β * ‖center q‖ := by
    unfold meanLength
    field_simp [(card_pos (ι := ι)).ne']
  rw [he]
  simp only [radialZ, one_smul]

/-- The normalization and both parts of the generated interaction are exact. -/
theorem interaction_eq (β : ℝ) (q : ι → SU2) :
    interaction β q = β * (Fintype.card ι : ℝ) * defect q - correction β q := by
  rw [interaction, partition_eq]
  simp only [zero_mul, sub_zero, tiltedCenter, zero_smul]
  rw [Real.log_div (mul_pos (Real.exp_pos _) (Z_pos _ _)).ne'
    (flatPartition_pos _ _).ne', Real.log_mul (Real.exp_pos _).ne' (Z_pos _ _).ne',
    Real.log_exp]
  unfold flatPartition
  rw [Real.log_mul (Real.exp_pos _).ne' (Z_pos _ _).ne', Real.log_exp, radial_center]
  unfold correction radialRemainder defect
  simp only [radialZ, one_smul]
  ring

theorem correction_bounds {β : ℝ} (hβ : 0 ≤ β) (q : ι → SU2)
    (hq : 1/2 ≤ meanLength q) : 0 ≤ correction β q ∧ correction β q ≤ 16 * defect q := by
  exact ⟨radialRemainder_nonneg (mul_nonneg hβ (card_pos (ι := ι)).le) (meanLength_bounds q).2,
    radialRemainder_le (mul_nonneg hβ (card_pos (ι := ι)).le) hq (meanLength_bounds q).2⟩

/-- A finite, additive loss for the actual integrated interaction. -/
theorem interaction_lower {β : ℝ} (hβ : 16 / (Fintype.card ι : ℝ) ≤ β)
    (q : ι → SU2) (hq : 1/2 ≤ meanLength q) :
    (β - 16 / (Fintype.card ι : ℝ)) * pairAction q ≤ interaction β q := by
  have hβ0 : 0 ≤ β := (div_nonneg (by norm_num) (card_pos (ι := ι)).le).trans hβ
  have hC := (correction_bounds hβ0 q hq).2
  have hd := defect_bounds q
  have he : (16 / (Fintype.card ι : ℝ)) * (Fintype.card ι : ℝ) = 16 :=
    div_mul_cancel₀ _ (card_pos (ι := ι)).ne'
  have hP : pairAction q ≤ (Fintype.card ι : ℝ) * defect q := by
    rw [pairAction_defect]
    exact sub_le_self _ (by positivity)
  have hh := mul_le_mul_of_nonneg_left hP (sub_nonneg.mpr hβ)
  have he' := congrArg (fun x : ℝ => x * defect q) he
  rw [interaction_eq]
  nlinarith only [hC, hh, he']

theorem coupling_bounds {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ coupling β (Fintype.card ι) ∧ coupling β (Fintype.card ι) ≤ β ∧
      β - 8 / (Fintype.card ι : ℝ) ≤ coupling β (Fintype.card ι) := by
  have hs := mul_nonneg hβ (card_pos (ι := ι)).le
  have hlo := SU2WilsonAveragedThermalResponse.radialMean_nonneg hs (by norm_num : (0 : ℝ) ≤ 1)
  have hhi := radialMean_le_one (β * Fintype.card ι) 1
  have h := normalizer_coefficient_le hs
  have hdiv : β * (1 - radialMean (β * Fintype.card ι) 1) ≤ 8 / (Fintype.card ι : ℝ) := by
    apply (le_div_iff₀ (card_pos (ι := ι))).mpr
    nlinarith only [h]
  unfold coupling
  refine ⟨mul_nonneg hβ hlo, ?_, ?_⟩
  · nlinarith
  · nlinarith only [hdiv]

lemma radial_linear_remainder {s r : ℝ} (hs : 0 ≤ s) (hr : 1/2 ≤ r) :
    |radialRemainder s r - s * (1 - radialMean s 1) * (1 - r)| ≤
      208 * (1 - r)^2 := by
  let F : ℝ → ℝ := fun x => radialRemainder s (1 + x)
  have hF : ContDiff ℝ ω F := (analytic_radialRemainder s).comp
    (contDiff_const.add contDiff_id)
  have hsecond (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      |iteratedFDeriv ℝ 2 F (t • (r - 1)) (fun _ : Fin 2 => r - 1)| ≤
        416 * (1 - r)^2 := by
    have hx : 1/2 ≤ 1 + t * (r - 1) := by nlinarith only [hr, ht.1, ht.2]
    have hh := radialRemainder_second_le_fourSixteen hs hx
    simp only [F, iteratedFDeriv_comp_add_left, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
      prod_const, card_univ, Fintype.card_fin, smul_eq_mul, iteratedDeriv_succ', iteratedDeriv_zero]
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hh.1]
    nlinarith only [mul_le_mul_of_nonneg_left hh.2 (sq_nonneg (r - 1))]
  have h := Mettapedia.Analysis.DirectionalTaylor.quadratic_taylor_remainder_le
    F hF (r - 1) hsecond
  have hd : HasDerivAt F (s * (radialMean s 1 - 1)) 0 := by
    simpa only [Function.comp_def, id_eq, add_zero, mul_one] using
      (hasDerivAt_radialRemainder s (1 + id 0)).comp 0
      ((hasDerivAt_id (0 : ℝ)).const_add 1)
  rw [fderiv_eq_deriv_mul, hd.deriv] at h
  simp only [F, add_sub_cancel, add_zero] at h
  have hz : radialRemainder s 1 = 0 := by simp [radialRemainder]
  rw [hz, sub_zero] at h
  have he : s * (radialMean s 1 - 1) * (r - 1) =
      s * (1 - radialMean s 1) * (1 - r) := by ring
  rw [he] at h
  convert h using 1
  ring

/-- The exact quadratic coefficient has a finite additive thermal loss.
After extracting it, the remaining value is fourth order in the boundary
plaquette scale. This statement does not assert a fourth-response norm. -/
theorem extracted_remainder {β : ℝ} (hβ : 0 ≤ β) (q : ι → SU2)
    (hq : 1/2 ≤ meanLength q) :
    |interaction β q - coupling β (Fintype.card ι) * pairAction q| ≤
      (β * Fintype.card ι / 2 + 208) * (defect q)^2 := by
  have h := radial_linear_remainder (mul_nonneg hβ (card_pos (ι := ι)).le)
    hq
  change |correction β q - (β * Fintype.card ι) *
    (1 - radialMean (β * Fintype.card ι) 1) * defect q| ≤ 208 * (defect q)^2 at h
  have hc := coupling_bounds (ι := ι) hβ
  have hquad : 0 ≤ coupling β (Fintype.card ι) * Fintype.card ι * (defect q)^2 / 2 := by
    positivity [hc.1]
  have he : interaction β q - coupling β (Fintype.card ι) * pairAction q =
      coupling β (Fintype.card ι) * Fintype.card ι * (defect q)^2 / 2 -
        (correction β q - (β * Fintype.card ι) *
          (1 - radialMean (β * Fintype.card ι) 1) * defect q) := by
    rw [interaction_eq, pairAction_defect]
    unfold coupling
    ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg hquad]
  have hm := mul_le_mul_of_nonneg_right hc.2.1
    (show 0 ≤ (Fintype.card ι : ℝ) * (defect q)^2 / 2 by positivity)
  nlinarith only [h, hm]

theorem extracted_remainder_compatible {β δ : ℝ} (hβ : 0 ≤ β)
    (hδ1 : δ ≤ 1/2) (q : ι → SU2) (v : SU2)
    (hregular : ∀ i, SU2WilsonBlockIntegration.potential (q i * v⁻¹) ≤ δ) :
    |interaction β q - coupling β (Fintype.card ι) * pairAction q| ≤
      (β * Fintype.card ι / 2 + 208) * δ^2 := by
  have hd := compatible_defect q v hregular
  have hq : 1/2 ≤ meanLength q := by unfold defect at hd; linarith
  apply (extracted_remainder hβ q hq).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith only [hd, (defect_bounds q).1]

/-- At the Wilson thermal scale the extracted value is O(p^4/beta).
This is the actual one-link integral, not an assumed effective action. -/
theorem extracted_remainder_thermal {β p : ℝ} (hβ : 0 < β) (hp : p^2 ≤ β)
    (q : ι → SU2) (v : SU2)
    (hregular : ∀ i, SU2WilsonBlockIntegration.potential (q i * v⁻¹) ≤ p^2/(2*β)) :
    |interaction β q - coupling β (Fintype.card ι) * pairAction q| ≤
      (Fintype.card ι : ℝ) * p^4 / (8*β) + 52*p^4/β^2 := by
  have hδ : p^2/(2*β) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h := extracted_remainder_compatible hβ.le hδ q v hregular
  convert h using 1
  field_simp
  ring

/-- The leading additive correction comes from the exact Haar Ward identity.
It is the coefficient of this star interaction, not an RG beta function. -/
theorem coupling_leading_error {β : ℝ} (hβ : 0 < β) :
    |coupling β (Fintype.card ι) - β + 3 / (2 * (Fintype.card ι : ℝ))| ≤
      64 / (β * (Fintype.card ι : ℝ)^2) := by
  have hm := card_pos (ι := ι)
  have h := SU2WilsonAveragedThermalResponse.radialMean_leading_error (mul_pos hβ hm)
  apply (le_div_iff₀ (mul_pos hβ (sq_pos_of_pos hm))).mpr
  rw [← abs_of_pos (mul_pos hβ (sq_pos_of_pos hm)), ← abs_mul]
  convert h using 1
  congr 1
  unfold coupling
  field_simp

theorem coupling_six_leading_error {β : ℝ} (hβ : 0 < β) :
    |coupling β 6 - β + 1/4| ≤ 16/(9*β) := by
  have h := coupling_leading_error (ι := Fin 6) hβ
  norm_num only [Fintype.card_fin, Nat.cast_ofNat] at h
  convert h using 1
  ring

omit [Nonempty ι] in
lemma center_transform (q : ι → SU2) (g h : SU2) :
    center (fun i => g * q i * h⁻¹) = quaternion g * center q * quaternion h⁻¹ := by
  simp only [WilsonStarSource.center, quaternion_mul, Finset.mul_sum, Finset.sum_mul]

omit [Nonempty ι] in
lemma meanLength_transform (q : ι → SU2) (g h : SU2) :
    meanLength (fun i => g * q i * h⁻¹) = meanLength q := by
  simp only [meanLength, center_transform, norm_mul, norm_quaternion, one_mul, mul_one]

theorem pairAction_gauge (q : ι → SU2) (g h : SU2) :
    pairAction (fun i => g * q i * h⁻¹) = pairAction q := by
  simp only [pairAction_eq, meanLength_transform]

theorem interaction_gauge (β : ℝ) (q : ι → SU2) (g h : SU2) :
    interaction β (fun i => g * q i * h⁻¹) = interaction β q := by
  simp only [interaction_eq, defect, correction, meanLength_transform]

theorem interaction_pos {β : ℝ} (hβ : 16 / (Fintype.card ι : ℝ) < β)
    (q : ι → SU2) (hq : 1/2 ≤ meanLength q) (hP : 0 < pairAction q) :
    0 < interaction β q :=
  (mul_pos (sub_pos.mpr hβ) hP).trans_le (interaction_lower hβ.le q hq)

omit [Nonempty ι] in
/-- The exponential of the extracted log interaction is the actual integrated
Wilson density, with its flat-star vacuum factor retained. -/
theorem density_eq (β : ℝ) (q : ι → SU2) :
    Real.exp (-interaction β q) * flatPartition (Fintype.card ι) β =
      ∫ v : SU2, Real.exp (-β * energy q v) := by
  rw [interaction, neg_neg, Real.exp_log (div_pos (partition_pos _ _ _ _)
    (flatPartition_pos _ _)), div_mul_cancel₀ _ (flatPartition_pos _ _).ne']
  simp [partition, tiltedEnergy]

/-- One tilted staple among six. No lattice realization is asserted by this
finite-star example. -/
def oneTiltedStaple (u : SU2) : Fin 6 → SU2 := fun i => if i = 0 then u else 1

lemma pairAction_oneTilted (u : SU2) :
    pairAction (oneTiltedStaple u) = (5/6 : ℝ) * SU2WilsonBlockIntegration.potential u := by
  simp [pairAction, oneTiltedStaple, Fin.sum_univ_succ, WilsonBianchi.potential_inverse]
  norm_num [SU2WilsonBlockIntegration.Thermal.potential_eq]
  ring

lemma axis_third_potential :
    SU2WilsonBlockIntegration.potential (SU2WilsonBlockIntegration.Thermal.axis 0 (Real.pi/3)) = 1/2 := by
  have h := SU2WilsonBlockIntegration.Thermal.scalar_axis 0 (Real.pi/3) (1 : SU2)
  have hs : SU2WilsonBlockIntegration.Thermal.scalar
      (SU2WilsonBlockIntegration.Thermal.axis 0 (Real.pi/3)) = 1/2 := by
    simpa [SU2WilsonBlockIntegration.Thermal.component, Real.cos_pi_div_three] using h
  rw [SU2WilsonBlockIntegration.Thermal.potential_eq, hs]
  norm_num

/-- A concrete, nonzero retained interaction of the six-staple Haar integral. -/
theorem nonzero_example {β : ℝ} (hβ : 8/3 < β) :
    let q := oneTiltedStaple (SU2WilsonBlockIntegration.Thermal.axis 0 (Real.pi/3))
    pairAction q = 5/12 ∧ 0 < interaction β q := by
  dsimp only
  have hP : pairAction (oneTiltedStaple (SU2WilsonBlockIntegration.Thermal.axis 0 (Real.pi/3))) = 5/12 := by
    rw [pairAction_oneTilted, axis_third_potential]
    norm_num
  refine ⟨hP, interaction_pos (by norm_num; linarith) _ ?_ (by rw [hP]; norm_num)⟩
  have hd := compatible_defect (oneTiltedStaple (SU2WilsonBlockIntegration.Thermal.axis 0 (Real.pi/3)))
    (1 : SU2) (δ := 1/2) (by
      intro i
      simp only [oneTiltedStaple, inv_one, mul_one]
      split_ifs
      · rw [axis_third_potential]
      · norm_num [SU2WilsonBlockIntegration.Thermal.potential_eq])
  unfold defect at hd
  linarith

end Mettapedia.QuantumTheory.YangMills.WilsonStarInteraction
