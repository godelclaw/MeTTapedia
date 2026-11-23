/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentCorrectionLocality

/-!
# Stationary score compensation for selected Wilson roots

A constant complementary tangent, multiplied by the existing Haar
amplitude, gives an exact integration-by-parts correction to the selected
score. The finite-coupling stationary equation cancels the score's
linear jet. Its origin contact is the Schur form of the actual Hessian
with the Haar divergence contact on the free block.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
noncomputable section

open Finset MeasureTheory
open scoped Classical ContDiff InnerProductSpace Topology Quaternion

namespace Mettapedia.QuantumTheory.YangMills.WilsonCurrentStationaryResponse
open SU2WilsonCoordinates SU2WilsonAveragedRootedHistory SU2WilsonAveragedHaarHistory
open SU2WilsonAveragedRelativeEntropy SU2WilsonAveragedSmallFieldHessian
open SU2WilsonAveragedBlock WilsonCurrentWard WilsonCurrentScoreNormalForm
open WilsonHaarCompensation WilsonCurrentScoreForcing WilsonCurrentScoreEnergy
open SU2WilsonAveragedRegional (FactorIndex factorSupport card_factorSupport_le)
open SU2WilsonAveragedEntropy (normalizerThreshold)
open WilsonCurrentScoreRemainder
open WilsonCurrentHessianRemainder (chartFactor_second_bound complement_amplitudeField amplitudeField_mask_sub)
open WilsonCurrentCorrectionLocality (chart_hessian_sum)
open WilsonKernelGlobalJets (chartFactor_second_global globalFactorBudget globalFactorBudget_pos)
open WilsonBadCorrectionEnvelope
open WilsonHistoryCollarConcentration (selectedLogMass logSourceRate logSourceRate_pos
  noiseSourceEntropy zero_fiber_log_mass_source shellBudget_nonneg)
open WilsonHaarCorrectionMoments (amplitudeField integrable_continuous amplitude_bounds law_root_bound)
open WilsonBoundaryScoreForcing (coarsestIndex coarsestL coarsestL_apply olderL
  coarsest_kinetic_gap currentRate currentRate_pos)
open WilsonFlatKineticElimination (noiseRows)
open WilsonHistoryNormalizerBudget (current_regularized_kinetic)
open Mettapedia.ProbabilityTheory.LocalConvexity (mass)
open Mettapedia.ProbabilityTheory.LogConcave
open Mettapedia.Analysis.DirectionalTaylor (hessianProbe hessianProbe_smooth)

section ConstantCompensation

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- An exact product-Haar divergence with constant tangent coefficients. -/
def constantCorrection (H : (I → Vector) → ℝ) (m B : I → Vector) : ℝ :=
  ∑ i, scoreCorrection H (fun _ => 1) i (m i) B

lemma contDiff_constantCorrection (H : (I → Vector) → ℝ) (hH : ContDiff ℝ ω H)
    (m : I → Vector) : ContDiff ℝ ω (constantCorrection H m) :=
  ContDiff.sum (fun i _ => contDiff_scoreCorrection_all H _ hH contDiff_const i (m i))

lemma constantCorrection_mean_zero (H : (I → Vector) → ℝ) (hH : ContDiff ℝ ω H)
    (m : I → Vector) : (∫ B, constantCorrection H m B ∂law H) = 0 := by
  have hi (i : I) : Integrable (scoreCorrection H (fun _ => 1) i (m i)) (law H) :=
    integrable_continuous H _ (contDiff_scoreCorrection_all H _ hH contDiff_const i (m i)).continuous
  unfold constantCorrection
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [scoreCorrection_mean_zero H _ (hH.of_le (by simp)) contDiff_const, sum_const_zero]

lemma constantCorrection_pair (H f : (I → Vector) → ℝ) (hH : ContDiff ℝ ω H)
    (hf : ContDiff ℝ 1 f) (m : I → Vector) :
    (∫ B, f B * constantCorrection H m B ∂law H) =
      ∫ B, fderiv ℝ f B (amplitudeField B m) ∂law H := by
  have hi (i : I) : Integrable (fun B => f B * scoreCorrection H (fun _ => 1) i (m i) B) (law H) :=
    integrable_continuous H _ (hf.continuous.mul
      (contDiff_scoreCorrection_all H _ hH contDiff_const i (m i)).continuous)
  unfold constantCorrection
  simp_rw [mul_sum]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [← scoreCorrection_identity H _ f (hH.of_le (by simp)) contDiff_const hf, mul_one]
  have hj (i : I) : Integrable (fun B => amplitude i B * fderiv ℝ f B (Pi.single i (m i))) (law H) :=
    integrable_continuous H _ ((contDiff_amplitude i).continuous.mul
      ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const))
  rw [← integral_finsetSum _ (fun i _ => hj i)]
  apply integral_congr_ae
  filter_upwards [] with B
  have he : (∑ i, amplitude i B • Pi.single i (m i)) = amplitudeField B m := by
    funext i
    simp [amplitudeField, Pi.single_apply]
  rw [← he, map_sum]
  apply sum_congr rfl
  intro i _
  simp

private lemma constant_term_first (H : (I → Vector) → ℝ) (hH : ContDiff ℝ ω H)
    (i : I) (m B : I → Vector) :
    fderiv ℝ (scoreCorrection H (fun _ => 1) i (m i)) 0 B =
      hessianProbe H B (Pi.single i (m i)) 0 + (4/3 : ℝ) * ⟪B i, m i⟫_ℝ := by
  let e : I → Vector := Pi.single i (m i)
  let D (x : I → Vector) := fderiv ℝ H x e
  let J (x : I → Vector) := fderiv ℝ (amplitude i) x e
  have hdω : ContDiff ℝ ω D := (hH.fderiv_right (by simp)).clm_apply contDiff_const
  have hjω : ContDiff ℝ ω J := ((contDiff_amplitude i).fderiv_right (by simp)).clm_apply contDiff_const
  have hd : ContDiff ℝ 1 D := hdω.of_le (by simp)
  have hj : ContDiff ℝ 1 J := hjω.of_le (by simp)
  have ha : ContDiff ℝ 1 (amplitude (ι := I) i) := (contDiff_amplitude i).of_le (by simp)
  have he : scoreCorrection H (fun _ => 1) i (m i) =
      fun x => amplitude i x * D x - 2 * J x := by
    funext x
    simp [scoreCorrection, D, J, e]
  have hd0 : fderiv ℝ D 0 B = hessianProbe H B e 0 :=
    fderiv_directional H (hH.of_le (by simp)) 0 B e
  have hj0 : fderiv ℝ J 0 B = -(2/3 : ℝ) * ⟪B i, m i⟫_ℝ := by
    rw [fderiv_directional (amplitude i) ((contDiff_amplitude i).of_le (by simp)) 0 B e,
      amplitude_hessian]
    simp [e]
  rw [he, fderiv_fun_sub ((ha.mul hd).differentiable (by norm_num) 0)
    ((contDiff_const.mul hj).differentiable (by norm_num) 0)]
  simp only [_root_.sub_apply]
  rw [fderiv_mul_apply _ _ ha hd, fderiv_mul_apply _ _ contDiff_const hj]
  simp only [amplitude_zero, amplitude_first_zero, fderiv_const_apply, _root_.zero_apply,
    mul_zero, add_zero, hd0, hj0]
  ring

lemma constantCorrection_first (H : (I → Vector) → ℝ) (hH : ContDiff ℝ ω H)
    (m B : I → Vector) :
    fderiv ℝ (constantCorrection H m) 0 B = regularizedForm H B m := by
  unfold constantCorrection
  rw [fderiv_fun_sum (fun i _ =>
    (contDiff_scoreCorrection_all H _ hH contDiff_const i (m i)).differentiable (by simp) 0),
    _root_.sum_apply]
  simp only [constant_term_first H hH, regularizedForm, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, sum_add_distrib, ← mul_sum, massPairL_apply]
  unfold hessianProbe
  rw [← map_sum]
  congr 2
  funext i
  simp [Pi.single_apply]

/-- Completing the score square costs just its mixed Haar contact. -/
lemma score_square_le_of_residual (H f : (I → Vector) → ℝ) (hH : ContDiff ℝ ω H)
    (hf : ContDiff ℝ 1 f) (m : I → Vector) {ε : ℝ} (hε : 0 < ε) :
    (1 - ε) * (∫ B, (f B)^2 ∂law H) ≤
      -(∫ B, fderiv ℝ f B (amplitudeField B m) ∂law H) +
        (4 * ε)⁻¹ * (∫ B, (f B + constantCorrection H m B)^2 ∂law H) := by
  let W := constantCorrection H m
  have hW := (contDiff_constantCorrection H hH m).continuous
  have hF := hf.continuous
  have hi : Integrable (fun B => (f B)^2) (law H) := integrable_continuous H _ (hF.pow 2)
  have hj : Integrable (fun B => (f B + W B)^2) (law H) :=
    integrable_continuous H _ ((hF.add hW).pow 2)
  have hk : Integrable (fun B => f B * W B) (law H) := integrable_continuous H _ (hF.mul hW)
  have hp (B : I → Vector) : (f B)^2 + f B * W B ≤
      ε * (f B)^2 + (4 * ε)⁻¹ * (f B + W B)^2 := by
    have he : 0 < 4 * ε := by positivity
    apply (le_of_mul_le_mul_left ?_ he)
    have hm : 4 * ε * (4 * ε)⁻¹ = 1 := mul_inv_cancel₀ he.ne'
    conv_rhs => rw [mul_add, ← mul_assoc (4 * ε) ((4 * ε)⁻¹), hm, one_mul]
    nlinarith only [sq_nonneg (2 * ε * f B - (f B + W B))]
  have hh := integral_mono (hi.add hk) ((hi.const_mul ε).add (hj.const_mul _)) hp
  change (∫ B, (f B)^2 + f B * W B ∂law H) ≤
    ∫ B, ε * (f B)^2 + (4 * ε)⁻¹ * (f B + W B)^2 ∂law H at hh
  rw [integral_add hi hk, integral_add (hi.const_mul ε) (hj.const_mul _),
    integral_const_mul, integral_const_mul] at hh
  rw [show (∫ B, f B * W B ∂law H) = ∫ B, fderiv ℝ f B (amplitudeField B m) ∂law H from
    constantCorrection_pair H f hH hf m] at hh
  dsimp only [W] at hh
  linarith only [hh]

end ConstantCompensation

/-- The actual finite-coupling stationary equation in the free coordinates. -/
def Stationary (n j : ℕ) (β α : ℝ) (S : Finset (NoiseIndex n j))
    (A : S → Vector) (m : Complement n j S → Vector) : Prop :=
  ∀ B, regularizedForm (fiberRawCost n j β α S) m B =
    -fderiv ℝ (compensatedScore n j β α S A 0) 0 B

lemma exists_stationary {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S → Vector) :
    ∃ m : Complement n j S → Vector, Stationary n j β α S A m := by
  let H := fiberRawCost n j β α S
  obtain ⟨L, hL⟩ := exists_solve_operator (regularizedForm H)
    (regularizedForm_pos H (fiberRawCost_hessian_nonneg hα hβ n j S))
  let f := fderiv ℝ (compensatedScore n j β α S A 0) 0
  exact ⟨L (-f), fun B => hL (-f) B⟩

lemma stationary_residual_first_zero (n j : ℕ) (β α : ℝ)
    (S : Finset (NoiseIndex n j)) (A : S → Vector) (m : Complement n j S → Vector)
    (hm : Stationary n j β α S A m) :
    fderiv ℝ (compensatedScore n j β α S A 0 +
      constantCorrection (fiberRawCost n j β α S) m) 0 = 0 := by
  let H := fiberRawCost n j β α S
  let f := compensatedScore n j β α S A 0
  have hH : ContDiff ℝ ω H := contDiff_fiberRawCost n j β α S
  have hf : ContDiff ℝ ω f := contDiff_compensatedScore_all n j β α S A 0
  change fderiv ℝ (f + constantCorrection H m) 0 = 0
  rw [fderiv_add (hf.differentiable (by simp) 0)
    ((contDiff_constantCorrection H hH m).differentiable (by simp) 0)]
  ext B
  simp only [_root_.add_apply, _root_.zero_apply, constantCorrection_first H hH,
    regularizedForm_symm H (hH.of_le (by simp)) B m]
  have he : regularizedForm H m B = -fderiv ℝ f 0 B := hm B
  rw [he, add_neg_cancel]

lemma stationary_residual_mean_zero (n j : ℕ) (β α : ℝ)
    (S : Finset (NoiseIndex n j)) (A : S → Vector) (m : Complement n j S → Vector) :
    (∫ B, (compensatedScore n j β α S A 0 +
      constantCorrection (fiberRawCost n j β α S) m) B
      ∂freeMarginalFiberLaw n j β α 1 (fun _ => 1) S 0) = 0 := by
  let H := fiberRawCost n j β α S
  let f := compensatedScore n j β α S A 0
  let W := constantCorrection H m
  have hH : ContDiff ℝ ω H := contDiff_fiberRawCost n j β α S
  have hf : Continuous f := (contDiff_compensatedScore_all n j β α S A 0).continuous
  have hi := integrable_continuous H f hf
  have hw := integrable_continuous H W (contDiff_constantCorrection H hH m).continuous
  rw [← law_fiberRawCost]
  change (∫B,f B + W B ∂law H) = 0
  rw [integral_add hi hw, show (∫ B, W B ∂law H) = 0 from constantCorrection_mean_zero H hH m,
    add_zero]
  rw [show law H = freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0 from law_fiberRawCost n j β α S]
  exact compensated_score_mean_zero n j β α S A 0

lemma stationary_residual_value_zero {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S → Vector) (m : Complement n j S → Vector) :
    (compensatedScore n j β α S A 0 +
      constantCorrection (fiberRawCost n j β α S) m) 0 = 0 := by
  have hV := fixedChartCost_first_zero hα hβ n j 1 (identity_flat n)
  have hH := fiberRawCost_first_zero hα hβ n j S
  simp only [Pi.add_apply, selected_score_eq_raw, map_zero, hV, _root_.zero_apply,
    zero_add, constantCorrection, scoreCorrection, amplitude_first_zero, hH,
    fderiv_const_apply, mul_zero, sub_zero, sum_const_zero]

lemma selected_score_mixed (n j : ℕ) (β α : ℝ)
    (S : Finset (NoiseIndex n j)) (A : S → Vector) (B C : Complement n j S → Vector) :
    fderiv ℝ (compensatedScore n j β α S A 0) B C =
      hessianProbe (fixedChartCost n j β α 1) (complementL S C)
        (joinSelectedLinear S (A,0)) (complementL S B) := by
  let H := fixedChartCost n j β α 1
  let Y := joinSelectedLinear S (A,0)
  let f (X : HistoryTangent n j) := fderiv ℝ H X Y
  have hH : ContDiff ℝ ω H := contDiff_fixedChartCost n j β α 1
  have hfω : ContDiff ℝ ω f := (hH.fderiv_right (by simp)).clm_apply contDiff_const
  have hf : ContDiff ℝ 1 f := hfω.of_le (by simp)
  have he : compensatedScore n j β α S A 0 = fun X => f (complementL S X) :=
    funext (selected_score_eq_raw n j β α S A)
  rw [he, fderiv_comp_linear_apply _ hf (complementL S)]
  exact fderiv_directional H (hH.of_le (by simp)) _ _ _

private lemma fiber_origin_form (n j : ℕ) (β α : ℝ)
    (S : Finset (NoiseIndex n j)) (B C : Complement n j S → Vector) :
    regularizedForm (fiberRawCost n j β α S) B C =
      hessianProbe (fixedChartCost n j β α 1) (complementL S B) (complementL S C) 0 +
        (4/3 : ℝ) * massPairL B C := by
  have hH : fiberRawCost n j β α S =
      fun X => fixedChartCost n j β α 1 (complementL S X) :=
    funext (fiberRawCost_eq_full n j β α S)
  simp only [regularizedForm, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [hH, hessian_comp_linear_apply _
    ((contDiff_fixedChartCost n j β α 1).of_le (by simp)) (complementL S), map_zero]
  rfl

lemma origin_stationary_contact (n j : ℕ) (β α : ℝ)
    (S : Finset (NoiseIndex n j)) (A : S → Vector) (m : Complement n j S → Vector)
    (hm : Stationary n j β α S A m) :
    hessianProbe (fixedChartCost n j β α 1)
        (joinSelectedLinear S (A,0)) (joinSelectedLinear S (A,0)) 0 +
      fderiv ℝ (compensatedScore n j β α S A 0) 0 m =
    hessianProbe (fixedChartCost n j β α 1)
        (joinSelectedLinear S (A,m)) (joinSelectedLinear S (A,m)) 0 +
      (4/3 : ℝ) * mass m := by
  let Y := joinSelectedLinear S (A,0)
  let Z := complementL S m
  let H := fixedChartCost n j β α 1
  have hstat := hm m
  rw [fiber_origin_form, massPairL_self, selected_score_mixed, map_zero] at hstat
  have he : joinSelectedLinear S (A,m) = Y + Z := by
    have hh := map_add (joinSelectedLinear S) (A,0) (0,m)
    have hZ : joinSelectedLinear S (0,m) = Z := rfl
    simpa only [Y, hZ, Prod.mk_add_mk, add_zero, zero_add] using hh
  have h2 : ContDiff ℝ 2 H := (contDiff_fixedChartCost n j β α 1).of_le (by simp)
  have hsym : hessianProbe H Z Y 0 = hessianProbe H Y Z 0 :=
    (h2.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq _ _
  rw [he, selected_score_mixed, map_zero]
  change hessianProbe H Y Y 0 + hessianProbe H Z Y 0 =
    hessianProbe H (Y + Z) (Y + Z) 0 + (4/3 : ℝ) * mass m
  change hessianProbe H Z Z 0 + (4/3 : ℝ) * mass m = -hessianProbe H Z Y 0 at hstat
  unfold hessianProbe at hstat hsym ⊢
  simp only [map_add, _root_.add_apply, ← hsym]
  linarith only [hstat]

private lemma selected_mass_le_coarsest (n j : ℕ) (S : Finset (NoiseIndex n j))
    (hS : IsCurrent S) (A : S → Vector) (m : Complement n j S → Vector) :
    mass A ≤ mass (coarsestL n j (joinSelectedLinear S (A,m))) := by
  classical
  let D := coarsestL n j (joinSelectedLinear S (A,m))
  choose u hu using (fun i : S => hS i.val i.property)
  have hinj : Function.Injective u := by
    intro i l h
    apply Subtype.ext
    rw [← hu i, ← hu l, h]
  have hD (i : S) : D (u i) = A i := by
    dsimp only [D, coarsestL_apply]
    rw [hu i]
    change (if h : i.val ∈ S then A ⟨i.val,h⟩ else m ⟨i.val,h⟩) = A i
    rw [dite_eq_left i.property]
  unfold mass
  calc
    _ = ∑i : S, ‖D (u i)‖^2 := by simp only [hD]
    _ = ∑k ∈ univ.image u, ‖D k‖^2 := by
      rw [sum_image (fun i _ l _ h => hinj h)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- The actual finite-coupling origin Schur form has a current-layer
reserve independent of both volume and finer history depth. -/
theorem origin_stationary_contact_lower {α β : ℝ} (hα : 4 ≤ α) (hβ : 0 ≤ β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S)
    (A : S → Vector) (m : Complement n j S → Vector)
    (hm : Stationary n j β α S A m) :
    β * currentRate * mass A + (4/3 : ℝ) * mass m ≤
      hessianProbe (fixedChartCost n j β α 1)
          (joinSelectedLinear S (A,0)) (joinSelectedLinear S (A,0)) 0 +
        fderiv ℝ (compensatedScore n j β α S A 0) 0 m := by
  let Y := joinSelectedLinear S (A,m)
  have hmass := selected_mass_le_coarsest n j S hS A m
  have hk := coarsest_kinetic_gap hα n j 1 (identity_flat n) Y
  change currentRate * mass (coarsestL n j Y) ≤ _ at hk
  have hu := (mul_le_mul_of_nonneg_left hmass currentRate_pos.le).trans hk
  have hH := fixedChartCost_hessian_lower (by linarith : 0 ≤ α) hβ n j 1 (identity_flat n) Y
  have hh := (mul_le_mul_of_nonneg_left hu hβ).trans hH
  rw [origin_stationary_contact n j β α S A m hm]
  exact add_le_add_left (by simpa only [mul_assoc, hessianProbe, Y] using hh) _

lemma chartFactor_hessian_apply_le (n j : ℕ) (β α : ℝ)
    (f : FactorIndex n j) (X Y Z : HistoryTangent n j) {K : ℝ}
    (hK : ‖iteratedFDeriv ℝ 2 (chartFactor n j β α 1 f) (mask (factorSupport n j f) X)‖ ≤ K) :
    |hessianProbe (chartFactor n j β α 1 f) Y Z X| ≤
      K * ‖mask (factorSupport n j f) Y‖ * ‖mask (factorSupport n j f) Z‖ := by
  let F := chartFactor n j β α 1 f
  let P := mask (factorSupport n j f)
  have h := P.iteratedFDeriv_comp_right (analytic_chartFactor n j β α 1 f) X
    (by simp : (2 : ℕ∞ω) ≤ ω)
  change iteratedFDeriv ℝ 2 (F ∘ P) X = _ at h
  rw [← chartFactor_project n j β α 1 f] at h
  have he : hessianProbe F Y Z X = iteratedFDeriv ℝ 2 F X ![Y,Z] := by
    simp only [hessianProbe, iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change |hessianProbe F Y Z X| ≤ K * ‖P Y‖ * ‖P Z‖
  rw [he, h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hb := (iteratedFDeriv ℝ 2 F (P X)).le_opNorm (fun i : Fin 2 => P (![Y,Z] i))
  simp only [Real.norm_eq_abs, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_right hK (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
    (by ring))

private lemma continuous_amplitudeField_fixed {I : Type*} [Fintype I] (Z : I → Vector) :
    Continuous (fun B : I → Vector => amplitudeField B Z) := by
  apply continuous_pi
  intro i
  change Continuous (fun B : I → Vector => amplitude i B • Z i)
  exact (contDiff_amplitude i).continuous.smul continuous_const

private lemma amplitude_difference_le_mask (n j : ℕ) (f : FactorIndex n j)
    (X Z : HistoryTangent n j) :
    ‖mask (factorSupport n j f) (amplitudeField X Z - Z)‖ ≤ ‖mask (factorSupport n j f) Z‖ := by
  let P := mask (factorSupport n j f)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg (P Z))).mpr
  intro i
  by_cases hi : i ∈ factorSupport n j f
  · have h := amplitude_bounds i X
    have ha : |amplitude i X - 1| ≤ 1 := abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩
    have he : amplitudeField X Z i - Z i = (amplitude i X - 1) • Z i := by
      simp only [amplitudeField, sub_smul, one_smul]
    rw [mask_apply, ite_eq_left hi, Pi.sub_apply, he, norm_smul, Real.norm_eq_abs]
    have hh := norm_le_pi_norm (P Z) i
    simpa only [P, mask_apply, ite_eq_left hi, one_mul] using
      (mul_le_mul_of_nonneg_right ha (norm_nonneg (Z i))).trans (by
        simpa only [P, mask_apply, ite_eq_left hi, one_mul] using hh)
  · simpa only [P, mask_apply, ite_eq_right hi, norm_zero] using norm_nonneg (P Z)

private lemma mixed_amplitude_factor_bound {α β : ℝ} (hα : 0 < α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (f : FactorIndex n j)
    (B : Complement n j S → Vector) (Y Z : HistoryTangent n j)
    (hB : ∀i, ‖B i‖ ≤ Real.pi) :
    |hessianProbe (chartFactor n j β α 1 f)
      (amplitudeField (complementL S B) Z - Z) Y (complementL S B)| ≤
    (factorFourthBudget / logSourceRate α j +
      β^2 * badFactorBudget * Real.exp (-(logSourceRate α j * β * (1/66 : ℝ)^2))) *
      (‖mask (factorSupport n j f) Y‖ * ‖mask (factorSupport n j f) Z‖) *
      Real.exp (logSourceRate α j * β * selectedLogMass S (factorSupport n j f) B) := by
  let X := complementL S B
  let D := factorSupport n j f
  let P := mask D
  let Z' := amplitudeField X Z - Z
  let M := selectedLogMass S D B
  let σ := logSourceRate α j
  let t := σ * β
  let r : ℝ := 1/66
  let a := factorFourthBudget / σ
  let b := β^2 * badFactorBudget * Real.exp (-(t*r^2))
  let w := ‖P Y‖ * ‖P Z‖
  let E := Real.exp (t*M)
  have ht : 0 < t := mul_pos (logSourceRate_pos hα j) (by linarith)
  have hw : 0 ≤ w := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have ha : 0 ≤ a := div_nonneg factorFourthBudget_pos.le (logSourceRate_pos hα j).le
  have hb : 0 ≤ b := by dsimp only [b]; positivity [badFactorBudget_pos]
  have hE : 0 ≤ E := (Real.exp_pos _).le
  change |hessianProbe (chartFactor n j β α 1 f) Z' Y X| ≤ (a+b)*w*E
  by_cases hsmall : ∀i ∈ D, ‖X i‖ ≤ r
  · have hX := masked_chart_small n j D X hsmall
    have hk := chartFactor_second_bound n hα.le hα8 hβ j 1 (P X) hX f
    have hh := chartFactor_hessian_apply_le n j β α f X Z' Y hk
    have hdiff : ‖P Z'‖ ≤ (‖P X‖^2 / 3) * ‖P Z‖ := by
      apply amplitudeField_mask_sub
      intro i hi
      have h := norm_le_pi_norm (P X) i
      simpa only [P, mask_apply, ite_eq_left hi] using h
    have hm : ‖P X‖^2 ≤ M := mask_square D X
    have hp : β * factorFourthBudget * M ≤ a * E := by
      have he : t*M ≤ E := by dsimp only [E]; linarith only [Real.add_one_le_exp (t*M)]
      have h := mul_le_mul_of_nonneg_left he ha
      have hc : a*(t*M) = β*factorFourthBudget*M := by
        dsimp only [a,t]; field_simp [(logSourceRate_pos hα j).ne', show σ ≠ 0 from (logSourceRate_pos hα j).ne']
      rwa [hc] at h
    have hprod := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdiff (by positivity [factorFourthBudget_pos] : 0 ≤ 2*β*factorFourthBudget))
      (norm_nonneg (P Y))
    have hq := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hm (by positivity [factorFourthBudget_pos] :
        0 ≤ β*factorFourthBudget)).trans hp) hw
    exact hh.trans (by nlinarith only [hprod,hq,mul_nonneg (mul_nonneg hb hw) hE,
      show 0 ≤ β*factorFourthBudget*‖P X‖^2*w by positivity [factorFourthBudget_pos]])
  · have hroot := complement_principal n j S B hB
    have hX : ∀i, ‖P X i‖ ≤ Real.pi := by
      intro i
      by_cases hi : i ∈ D
      · rw [show P X i = X i by simp [P, mask_apply, hi]]
        exact hroot i
      · simp [P, mask_apply, hi, Real.pi_pos.le]
    have hk := chartFactor_second_global n hα.le hα8 hβ j 1 (P X) hX f
    have hh := chartFactor_hessian_apply_le n j β α f X Z' Y hk
    have hdiff := amplitude_difference_le_mask n j f X Z
    push Not at hsmall
    obtain ⟨i,hi,hbig⟩ := hsmall
    have hM : r^2 ≤ M := (pow_le_pow_left₀ (by positivity : 0 ≤ r) hbig.le 2).trans
      (single_le_sum (fun k _ => sq_nonneg ‖X k‖) hi)
    have he : 1 ≤ Real.exp (-(t*r^2))*E := by
      dsimp only [E]
      rw [← Real.exp_add, Real.one_le_exp_iff]
      linarith only [mul_le_mul_of_nonneg_left hM ht.le]
    have hpay := mul_le_mul_of_nonneg_left he (mul_nonneg
      (mul_nonneg (sq_nonneg β) badFactorBudget_pos.le) hw)
    have hG : 2*globalFactorBudget ≤ badFactorBudget := by
      unfold badFactorBudget
      nlinarith only [factorFourthBudget_pos,
        mul_nonneg Real.pi_pos.le WilsonConditionalThird.factorThirdBudget_pos.le]
    have hG' := mul_le_mul_of_nonneg_right hG (mul_nonneg (sq_nonneg β) hw)
    have hprod := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdiff (by positivity [globalFactorBudget_pos] :
        0 ≤ 2*β^2*globalFactorBudget)) (norm_nonneg (P Y))
    exact hh.trans (by dsimp only [b] at *; nlinarith only [hprod,hG',hpay,mul_nonneg (mul_nonneg ha hw) hE])

private lemma mean_fixed_mixed_error {α β : ℝ}
    (hα : 0 < α) (hα8 : α ≤ 8) (j : ℕ) (hβd : normalizerThreshold α 1 j ≤ β)
    (hβ : 1 ≤ β) (n : ℕ) (S : Finset (NoiseIndex n j)) (Y Z : HistoryTangent n j) :
    |(∫ B, hessianProbe (fixedChartCost n j β α 1) Z Y (complementL S B)
      ∂freeMarginalFiberLaw n j β α 1 (fun _ => 1) S 0) -
      hessianProbe (fixedChartCost n j β α 1) Z Y 0| ≤
    (meanContactError α j β / 2) * (mass Y + mass Z) := by
  let V := fixedChartCost n j β α 1
  let μ := freeMarginalFiberLaw n j β α 1 (fun _ => 1) S 0
  let H := fiberRawCost n j β α S
  have hH : ContDiff ℝ ω V := contDiff_fixedChartCost n j β α 1
  have h2 : ContDiff ℝ 2 V := hH.of_le (by simp)
  have he (X : HistoryTangent n j) : hessianProbe V Z Y X =
      (hessianProbe V (Y+Z) (Y+Z) X - hessianProbe V (Y-Z) (Y-Z) X) / 4 := by
    have hs : hessianProbe V Z Y X = hessianProbe V Y Z X :=
      (h2.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq _ _
    unfold hessianProbe at hs ⊢
    simp only [map_add, map_sub, _root_.add_apply, _root_.sub_apply, ← hs]
    ring
  have hI (A : HistoryTangent n j) : Integrable (fun B=>hessianProbe V A A (complementL S B)) μ :=
    integrable_continuous H _ ((hessianProbe_smooth V hH A A).continuous.comp (complementL S).continuous)
  have hs := mean_hessianProbe_zero_fiber hα hα8 j hβd hβ n S (Y+Z)
  have hd := mean_hessianProbe_zero_fiber hα hα8 j hβd hβ n S (Y-Z)
  have hpar : mass (Y+Z) + mass (Y-Z) = 2*(mass Y+mass Z) := by
    unfold mass
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [Pi.add_apply, Pi.sub_apply, norm_add_sq_real, norm_sub_sq_real]
    ring
  change |(∫B,hessianProbe V Z Y (complementL S B) ∂μ)-hessianProbe V Z Y 0|≤_
  simp_rw [he]
  rw [integral_div, integral_sub (hI (Y+Z)) (hI (Y-Z))]
  have h : |(∫B,hessianProbe V (Y+Z) (Y+Z) (complementL S B) ∂μ)-
       hessianProbe V (Y+Z) (Y+Z) 0| +
      |(∫B,hessianProbe V (Y-Z) (Y-Z) (complementL S B) ∂μ)-
       hessianProbe V (Y-Z) (Y-Z) 0| ≤
      meanContactError α j β * (mass (Y+Z)+mass (Y-Z)) := by
    rw [mul_add]
    exact add_le_add hs hd
  rw [hpar] at h
  have hab := abs_sub
    ((∫B,hessianProbe V (Y+Z) (Y+Z) (complementL S B) ∂μ)-hessianProbe V (Y+Z) (Y+Z) 0)
    ((∫B,hessianProbe V (Y-Z) (Y-Z) (complementL S B) ∂μ)-hessianProbe V (Y-Z) (Y-Z) 0)
  rw [← sub_div, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  have hdifference :
      ((∫B,hessianProbe V (Y+Z) (Y+Z) (complementL S B) ∂μ) -
        (∫B,hessianProbe V (Y-Z) (Y-Z) (complementL S B) ∂μ)) -
      (hessianProbe V (Y+Z) (Y+Z) 0 - hessianProbe V (Y-Z) (Y-Z) 0) =
      ((∫B,hessianProbe V (Y+Z) (Y+Z) (complementL S B) ∂μ)-hessianProbe V (Y+Z) (Y+Z) 0) -
      ((∫B,hessianProbe V (Y-Z) (Y-Z) (complementL S B) ∂μ)-hessianProbe V (Y-Z) (Y-Z) 0) := by ring
  rw [hdifference]
  exact (div_le_div_of_nonneg_right (hab.trans h) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

private lemma mean_amplitude_mixed_error {α β : ℝ} (hα : 0 < α) (hα8 : α ≤ 8)
    (j : ℕ) (hβd : normalizerThreshold α 1 j ≤ β) (hβ : 1 ≤ β)
    (n : ℕ) (S : Finset (NoiseIndex n j)) (Y Z : HistoryTangent n j) :
    |∫ B, hessianProbe (fixedChartCost n j β α 1)
      (amplitudeField (complementL S B) Z-Z) Y (complementL S B)
      ∂freeMarginalFiberLaw n j β α 1 (fun _ => 1) S 0| ≤
    (meanContactError α j β/2)*(mass Y+mass Z) := by
  let V := fixedChartCost n j β α 1
  let H := fiberRawCost n j β α S
  let μ := law H
  let X := complementL S
  let W (B : Complement n j S → Vector) := amplitudeField (X B) Z - Z
  let w (f : FactorIndex n j) := ‖mask (factorSupport n j f) Y‖ * ‖mask (factorSupport n j f) Z‖
  let E (f : FactorIndex n j) (B : Complement n j S → Vector) :=
    Real.exp (logSourceRate α j * β * selectedLogMass S (factorSupport n j f) B)
  let K := factorFourthBudget/logSourceRate α j +
    β^2*badFactorBudget*Real.exp (-(logSourceRate α j*β*(1/66:ℝ)^2))
  let h := noiseSourceEntropy α j
  have hμ : μ = freeMarginalFiberLaw n j β α 1 (fun _ => 1) S 0 := law_fiberRawCost n j β α S
  have hK : 0 ≤ K := by dsimp only [K]; positivity [factorFourthBudget_pos,logSourceRate_pos hα j,badFactorBudget_pos]
  have hE (f : FactorIndex n j) : Integrable (E f) μ := by
    apply integrable_continuous H
    unfold E selectedLogMass
    fun_prop
  have hEI (f : FactorIndex n j) : (∫B,E f B ∂μ) ≤ Real.exp (33*h) := by
    rw [hμ]
    apply (zero_fiber_log_mass_source hα j hβd n S _).trans
    have hc : ((factorSupport n j f).card : ℝ) ≤ 33 := by exact_mod_cast card_factorSupport_le n j f
    have hh : 0 ≤ h := by unfold h noiseSourceEntropy; linarith only [shellBudget_nonneg hα j]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hc hh).trans_eq (mul_comm _ _))
  have hV : ContDiff ℝ ω V := contDiff_fixedChartCost n j β α 1
  have hV1 : ContDiff ℝ ω (fderiv ℝ V) := hV.fderiv_right (by simp)
  have hV2 : ContDiff ℝ ω (fderiv ℝ (fderiv ℝ V)) := hV1.fderiv_right (by simp)
  have ha : Continuous (fun B : Complement n j S → Vector => amplitudeField (X B) Z) :=
    (continuous_amplitudeField_fixed Z).comp X.continuous
  have hi (U : (Complement n j S → Vector) → HistoryTangent n j) (hU : Continuous U) :
      Integrable (fun B=>hessianProbe V (U B) Y (X B)) μ :=
    integrable_continuous H _ (((hV2.continuous.comp X.continuous).clm_apply hU).clm_apply continuous_const)
  have hsum : (∑f,w f) ≤ (67/2:ℝ)*(mass Y+mass Z) := by
    calc
      _≤∑f : FactorIndex n j,(‖mask (factorSupport n j f) Y‖^2+
        ‖mask (factorSupport n j f) Z‖^2)/2 :=
        sum_le_sum (fun f _=>by
          dsimp only [w]
          nlinarith only [sq_nonneg (‖mask (factorSupport n j f) Y‖ - ‖mask (factorSupport n j f) Z‖)])
      _≤_ := by
        rw [←sum_div,sum_add_distrib]
        linarith only [sum_mask_square n j Y,sum_mask_square n j Z]
  have hpoint : ∀ᵐB ∂μ, |hessianProbe V (W B) Y (X B)|≤∑f : FactorIndex n j,K*w f*E f B := by
    filter_upwards [law_root_bound H] with B hB
    change |hessianProbe (fixedChartCost n j β α 1) (W B) Y (X B)|≤_
    rw [chart_hessian_sum]
    exact (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum (fun f _=>mixed_amplitude_factor_bound hα hα8 hβ n j S f B Y Z hB))
  have hI : Integrable (fun B=>∑f : FactorIndex n j,K*w f*E f B) μ :=
    integrable_finsetSum _ (fun f _=>(hE f).const_mul (K*w f))
  have hB := (abs_integral_le_integral_abs (f:=fun B=>hessianProbe V (W B) Y (X B)) (μ:=μ)).trans
    (integral_mono_ae (hi W (ha.sub continuous_const)).abs hI hpoint)
  rw [integral_finsetSum _ (fun f _=>(hE f).const_mul (K*w f))] at hB
  simp only [integral_const_mul] at hB
  rw [←hμ]
  change |∫B,hessianProbe V (W B) Y (X B) ∂μ| ≤ _
  calc
    _≤∑f : FactorIndex n j,K*w f*Real.exp (33*h) :=
      hB.trans (sum_le_sum (fun f _=>mul_le_mul_of_nonneg_left (hEI f)
        (mul_nonneg hK (mul_nonneg (norm_nonneg _) (norm_nonneg _)))))
    _=K*Real.exp (33*h)*(∑f,w f) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro f _
      ring
    _≤_ := (mul_le_mul_of_nonneg_left hsum (mul_nonneg hK (Real.exp_pos _).le)).trans_eq (by
      dsimp only [K,h,meanContactError]; ring)

/-- The mixed term in the stationary score estimate is controlled under
the actual full pinned law, including the Haar amplitude of the translation. -/
theorem mean_mixed_contact_error {α β : ℝ} (hα : 0 < α) (hα8 : α ≤ 8)
    (j : ℕ) (hβd : normalizerThreshold α 1 j ≤ β) (hβ : 1 ≤ β)
    (n : ℕ) (S : Finset (NoiseIndex n j)) (A : S → Vector) (m : Complement n j S → Vector) :
    |(∫ B, fderiv ℝ (compensatedScore n j β α S A 0) B (amplitudeField B m)
      ∂freeMarginalFiberLaw n j β α 1 (fun _ => 1) S 0) -
      fderiv ℝ (compensatedScore n j β α S A 0) 0 m| ≤
    meanContactError α j β * (mass A + mass m) := by
  let V := fixedChartCost n j β α 1
  let H := fiberRawCost n j β α S
  let μ := law H
  let X := complementL S
  let Y := joinSelectedLinear S (A,0)
  let Z := X m
  let W (B : Complement n j S → Vector) := amplitudeField (X B) Z - Z
  have hμ : μ = freeMarginalFiberLaw n j β α 1 (fun _ => 1) S 0 := law_fiberRawCost n j β α S
  have hV : ContDiff ℝ ω V := contDiff_fixedChartCost n j β α 1
  have hV1 : ContDiff ℝ ω (fderiv ℝ V) := hV.fderiv_right (by simp)
  have hV2 : ContDiff ℝ ω (fderiv ℝ (fderiv ℝ V)) := hV1.fderiv_right (by simp)
  have ha : Continuous (fun B : Complement n j S → Vector => amplitudeField (X B) Z) :=
    (continuous_amplitudeField_fixed Z).comp X.continuous
  have hi (U : (Complement n j S → Vector) → HistoryTangent n j) (hU : Continuous U) :
      Integrable (fun B=>hessianProbe V (U B) Y (X B)) μ :=
    integrable_continuous H _ (((hV2.continuous.comp X.continuous).clm_apply hU).clm_apply continuous_const)
  have hfBound := mean_amplitude_mixed_error hα hα8 j hβd hβ n S Y Z
  rw [←hμ] at hfBound
  change |∫B,hessianProbe V (W B) Y (X B) ∂μ| ≤ _ at hfBound
  have hI := integral_sub (hi (fun B=>amplitudeField (X B) Z) ha) (hi (fun _=>Z) continuous_const)
  have hdiff (B : Complement n j S → Vector) : hessianProbe V (W B) Y (X B) =
      hessianProbe V (amplitudeField (X B) Z) Y (X B)-hessianProbe V Z Y (X B) := by
    simp only [W,hessianProbe,map_sub,_root_.sub_apply]
  simp_rw [hdiff] at hfBound
  rw [hI] at hfBound
  have hb := mean_fixed_mixed_error hα hα8 j hβd hβ n S Y Z
  rw [←hμ] at hb
  rw [←hμ]
  have hscore (B : Complement n j S → Vector) :
      fderiv ℝ (compensatedScore n j β α S A 0) B (amplitudeField B m) =
        hessianProbe V (amplitudeField (X B) Z) Y (X B) := by
    rw [selected_score_mixed, complement_amplitudeField n j S]
  simp_rw [hscore]
  rw [selected_score_mixed, map_zero]
  change |(∫B,hessianProbe V (amplitudeField (X B) Z) Y (X B) ∂μ)-hessianProbe V Z Y 0|≤_
  have htel : (∫B,hessianProbe V (amplitudeField (X B) Z) Y (X B) ∂μ)-hessianProbe V Z Y 0=
      ((∫B,hessianProbe V (amplitudeField (X B) Z) Y (X B) ∂μ)-
        (∫B,hessianProbe V Z Y (X B) ∂μ))+
      ((∫B,hessianProbe V Z Y (X B) ∂μ)-hessianProbe V Z Y 0) := by ring
  rw [htel]
  refine (abs_add_le _ _).trans ((add_le_add hfBound hb).trans_eq ?_)
  dsimp only [Y,Z,X]
  rw [selectedDirection_mass, WilsonCurrentScoreEnergy.Gaussian.complement_mass]
  ring

lemma activeProjection_coordinate (n : ℕ) :
    ∀ j (i : NoiseIndex n j),
      (∀ B, activeProjection n j B i = B i) ∨ (∀ B, activeProjection n j B i = 0) := by
  intro j
  induction j with
  | zero => intro i; exact Or.inl (fun _ => rfl)
  | succ j ih =>
    cases j with
    | zero => intro i; exact Or.inl (fun _ => rfl)
    | succ j =>
      intro i
      cases i with
      | inl i =>
        rcases ih i with h | h
        · exact Or.inl (fun B => h (olderL n (j+1) B))
        · exact Or.inr (fun B => h (olderL n (j+1) B))
      | inr i => exact Or.inr (fun _ => rfl)

/-- The selected score sees only the first two history layers, including
in the mixed contact with the Haar-amplitude direction. -/
theorem mean_current_mixed_contact_error {α β : ℝ} (hα : 0 < α) (hα8 : α ≤ 8)
    (j : ℕ) (hβd : normalizerThreshold α 1 j ≤ β) (hβ : 1 ≤ β)
    (n : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S)
    (A : S → Vector) (m : Complement n j S → Vector) :
    |(∫ B, fderiv ℝ (compensatedScore n j β α S A 0) B (amplitudeField B m)
      ∂freeMarginalFiberLaw n j β α 1 (fun _ => 1) S 0) -
      fderiv ℝ (compensatedScore n j β α S A 0) 0 m| ≤
    meanContactError α j β * (mass A + mass (activeProjection n j (complementL S m))) := by
  let X := complementL S
  let P := activeProjection n j
  let m' (i : Complement n j S) := P (X m) i.val
  let C := coordinateScore n j β α 1 (coarsestL n j (joinSelectedLinear S (A,0)))
  let f := compensatedScore n j β α S A 0
  have hP : X m' = P (X m) := by
    funext i
    change (if h : i ∈ S then 0 else m' ⟨i,h⟩) = P (X m) i
    by_cases hi : i ∈ S
    · rcases activeProjection_coordinate n j i with h | h
      · rw [dite_eq_left hi, h (X m), complementL_apply, dite_eq_left hi]
      · rw [dite_eq_left hi, h (X m)]
    · exact dite_eq_right hi
  have hmactive : P (X m) = P (X m') := by
    rw [hP]
    funext i
    rcases activeProjection_coordinate n j i with h | h
    · exact (h (P (X m))).symm
    · rw [h (X m), h (P (X m))]
  have hamp (B : Complement n j S → Vector) :
      P (X (amplitudeField B m)) = P (X (amplitudeField B m')) := by
    change P (complementL S (amplitudeField B m)) =
      P (complementL S (amplitudeField B m'))
    rw [complement_amplitudeField n j S, complement_amplitudeField n j S]
    funext i
    rcases activeProjection_coordinate n j i with h | h
    · rw [h, h, hP]
      change amplitude i (X B) • X m i = amplitude i (X B) • P (X m) i
      rw [h (X m)]
    · rw [h, h]
  have he : f = fun B => C ((P.comp X) B) := by
    funext B
    rw [show f B=C (X B) from selected_score_eq_coordinate n j β α S hS A B]
    exact coordinateScore_active n j β α 1 _ (X B)
  have hC : ContDiff ℝ 1 C := (contDiff_coordinateScore n j β α 1 _).of_le (by simp)
  have hdir (B U V : Complement n j S → Vector) (h : P (X U) = P (X V)) :
      fderiv ℝ f B U = fderiv ℝ f B V := by
    rw [he, fderiv_comp_linear_apply _ hC (P.comp X), fderiv_comp_linear_apply _ hC (P.comp X)]
    change fderiv ℝ C (P (X B)) (P (X U)) = fderiv ℝ C (P (X B)) (P (X V))
    rw [h]
  have hm' : mass m' = mass (P (X m)) := by
    rw [←hP, WilsonCurrentScoreEnergy.Gaussian.complement_mass]
  have hh := mean_mixed_contact_error hα hα8 j hβd hβ n S A m'
  change |(∫ B, fderiv ℝ f B (amplitudeField B m') ∂_)-fderiv ℝ f 0 m'| ≤ _ at hh
  simp_rw [← hdir _ _ _ (hamp _)] at hh
  rw [← hdir 0 m m' hmactive, hm'] at hh
  exact hh

private lemma selected_origin_contact_upper {α β : ℝ} (hα : 4 ≤ α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S → Vector) :
    hessianProbe (fixedChartCost n j β α 1)
        (joinSelectedLinear S (A,0)) (joinSelectedLinear S (A,0)) 0 ≤
      β * (134 * factorFourthBudget) * mass A := by
  let Y := joinSelectedLinear S (A,0)
  change hessianProbe (fixedChartCost n j β α 1) Y Y 0 ≤ _
  rw [chart_hessian_sum]
  calc
    _ ≤ ∑f : FactorIndex n j, (2*β*factorFourthBudget)*‖mask (factorSupport n j f) Y‖^2 := by
      apply sum_le_sum
      intro f _
      exact (le_abs_self _).trans
        ((WilsonCurrentHessianRemainder.factor_second_mixed n j (by linarith) hα8 hβ f Y Y).trans_eq (by ring))
    _ ≤ _ := by
      rw [← mul_sum]
      have hm := sum_mask_square n j Y
      rw [show Y = joinSelectedLinear S (A,0) from rfl, selectedDirection_mass] at hm
      exact (mul_le_mul_of_nonneg_left hm (by positivity [factorFourthBudget_pos])).trans_eq (by ring)

private lemma stationary_form_le_contact {α β : ℝ} (hα : 4 ≤ α) (hβ : 0 ≤ β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S → Vector) (m : Complement n j S → Vector)
    (hm : Stationary n j β α S A m) :
    regularizedForm (fiberRawCost n j β α S) m m ≤
      hessianProbe (fixedChartCost n j β α 1)
        (joinSelectedLinear S (A,0)) (joinSelectedLinear S (A,0)) 0 := by
  have h := origin_stationary_contact n j β α S A m hm
  have hstat := hm m
  have h0 := fixedChartCost_hessian_lower (by linarith : 0 ≤ α) hβ n j 1 (identity_flat n)
    (joinSelectedLinear S (A,m))
  change _ ≤ hessianProbe _ _ _ _ at h0
  have hp : 0 ≤ β * ‖noiseRows n j α 1 (joinSelectedLinear S (A,m))‖^2 := by positivity
  have hm0 : 0 ≤ mass m := sum_nonneg (fun _ _ => sq_nonneg _)
  linarith only [h, hstat, h0, hp, hm0]

/-- The free tangent has a depth-uniform bound in the physical kinetic
norm. Its full-history counting mass retains the separate depth cost. -/
theorem stationary_shift_kinetic_le {α β : ℝ} (hα : 4 ≤ α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S → Vector) (m : Complement n j S → Vector)
    (hm : Stationary n j β α S A m) :
    ‖noiseRows n j α 1 (complementL S m)‖^2 ≤ 134 * factorFourthBudget * mass A := by
  have hb : 0 < β := by linarith
  have hq := (current_regularized_kinetic hα hb.le n j S m).1.trans
    ((stationary_form_le_contact hα hb.le n j S A m hm).trans
      (selected_origin_contact_upper hα hα8 hβ n j S A))
  have hm0 : 0 ≤ mass m := sum_nonneg (fun _ _ => sq_nonneg _)
  apply le_of_mul_le_mul_left _ hb
  nlinarith only [hq, hm0]

lemma stationary_shift_active_mass_le {α β : ℝ} (hα : 4 ≤ α) (hα8 : α ≤ 8) (hβ : 1 ≤ β)
    (n j : ℕ) (S : Finset (NoiseIndex n j)) (A : S → Vector) (m : Complement n j S → Vector)
    (hm : Stationary n j β α S A m) :
    mass (activeProjection n j (complementL S m)) ≤
      (134 * factorFourthBudget * twoLayerBudget) * mass A := by
  have hK := stationary_shift_kinetic_le hα hα8 hβ n j S A m hm
  exact (active_kinetic_mass hα n j 1 (identity_flat n) (complementL S m)).trans
    ((mul_le_mul_of_nonneg_left hK twoLayerBudget_pos.le).trans_eq (by ring))

/-- After the actual mixed contact is paid, only the stationary score
residual is subtracted from the explicit origin reserve and contact budget. -/
theorem stationary_selected_curvature_lower {α β : ℝ}
    (hα : 4 ≤ α) (hα8 : α ≤ 8) (j : ℕ) (hβd : normalizerThreshold α 1 j ≤ β) (hβ : 1 ≤ β)
    (n : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S)
    (A : S → Vector) (m : Complement n j S → Vector) (hm : Stationary n j β α S A m)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (β * (currentRate - ε * (134 * factorFourthBudget)) + (1-ε) * (2/3) -
      ((2-ε) + 134 * factorFourthBudget * twoLayerBudget) * meanContactBound α j) * mass A -
      (4 * ε)⁻¹ * (∫B,(compensatedScore n j β α S A 0 B +
        constantCorrection (fiberRawCost n j β α S) m B)^2
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0) ≤
    (1-ε) * deriv (deriv (fun t : ℝ => selectedCoordinateCost n j β α S (t • A))) 0 := by
  let ν := freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0
  let H := fiberRawCost n j β α S
  let f := compensatedScore n j β α S A 0
  let Y := joinSelectedLinear S (A,0)
  let Q := hessianProbe (fixedChartCost n j β α 1) Y Y 0
  let c := meanContactBound α j
  have ha : 0 < α := by linarith
  have hb : 0 ≤ β := by linarith
  have hc : 0 ≤ c := by
    unfold c meanContactBound
    positivity [factorFourthBudget_pos,logSourceRate_pos ha j,badFactorBudget_pos]
  have hH : ContDiff ℝ ω H := contDiff_fiberRawCost n j β α S
  have hf : ContDiff ℝ 1 f := (contDiff_compensatedScore_all n j β α S A 0).of_le (by simp)
  have hv := score_square_le_of_residual H f hH hf m hε
  rw [show law H = ν from law_fiberRawCost n j β α S] at hv
  have hcM := meanContactError_le ha j hb
  have hmA0 : 0 ≤ mass A := sum_nonneg (fun _ _=>sq_nonneg _)
  have hmm0 : 0 ≤ mass m := sum_nonneg (fun _ _=>sq_nonneg _)
  have hactive0 : 0 ≤ mass (activeProjection n j (complementL S m)) :=
    sum_nonneg (fun _ _=>sq_nonneg _)
  have hM := mean_current_mixed_contact_error ha hα8 j hβd hβ n S hS A m
  have hmixed := neg_le_of_abs_le (hM.trans
    (mul_le_mul_of_nonneg_right hcM (add_nonneg hmA0 hactive0)))
  have hC := mean_hessianProbe_zero_fiber ha hα8 j hβd hβ n S Y
  rw [show Y = joinSelectedLinear S (A,0) from rfl, selectedDirection_mass] at hC
  have hcontact := neg_le_of_abs_le (hC.trans
    (mul_le_mul_of_nonneg_right hcM hmA0))
  have hC' := mul_le_mul_of_nonneg_left hcontact (sub_nonneg.mpr hε1)
  have hQ := mul_le_mul_of_nonneg_left (selected_origin_contact_upper hα hα8 hβ n j S A) hε.le
  have hmass := mul_le_mul_of_nonneg_left (stationary_shift_active_mass_le hα hα8 hβ n j S A m hm) hc
  have hSchur := origin_stationary_contact_lower hα hb n j S hS A m hm
  rw [selectedCoordinateCost_signed_second n j β α S A 0]
  simp_rw [compensatedContact_zeroShift]
  unfold mass at hmixed hmm0 hC' hQ hmass hSchur ⊢
  dsimp only [ν,f,H,Y,c,Q] at hv hC' hQ hmass hSchur hmixed
  nlinarith only [hv, hC', hQ, hmass, hSchur, hmixed, hmm0]

/-- The share of the origin reserve used to complete the score square. -/
def stationarySlack : ℝ := currentRate / (4 * (134 * factorFourthBudget + currentRate))

/-- A threshold that pays both mean contact errors at fixed depth. -/
def stationaryContactThreshold (α : ℝ) (j : ℕ) : ℝ :=
  8 * (2 + 134 * factorFourthBudget * twoLayerBudget) *
    meanContactBound α j / currentRate

theorem selected_curvature_reserve_of_residual {α β : ℝ}
    (hα : 4 ≤ α) (hα8 : α ≤ 8) (j : ℕ) (hβd : normalizerThreshold α 1 j ≤ β) (hβ : 1 ≤ β)
    (hβc : stationaryContactThreshold α j ≤ β)
    (n : ℕ) (S : Finset (NoiseIndex n j)) (hS : IsCurrent S)
    (A : S → Vector) (m : Complement n j S → Vector) (hm : Stationary n j β α S A m)
    (hR : (∫B,(compensatedScore n j β α S A 0 B +
        constantCorrection (fiberRawCost n j β α S) m B)^2
        ∂freeMarginalFiberLaw n j β α 1 (fun _=>1) S 0) ≤
      stationarySlack * β * currentRate * mass A) :
    (β * currentRate / 4) * mass A ≤
      deriv (deriv (fun t : ℝ => selectedCoordinateCost n j β α S (t • A))) 0 := by
  let ε := stationarySlack
  let F := 134 * factorFourthBudget
  let C := meanContactBound α j
  have ha : 0 < α := by linarith
  have hF : 0 ≤ F := by dsimp only [F]; positivity [factorFourthBudget_pos]
  have hC : 0 ≤ C := by
    unfold C meanContactBound
    positivity [factorFourthBudget_pos,logSourceRate_pos ha j,badFactorBudget_pos]
  have he : 0 < ε := by unfold ε stationarySlack; positivity [factorFourthBudget_pos,currentRate_pos]
  have heq : ε * (F+currentRate) = currentRate/4 := by
    change currentRate/(4*(F+currentRate))*(F+currentRate) = _
    field_simp [ne_of_gt (add_pos_of_nonneg_of_pos hF currentRate_pos)]
  have hef : ε*F ≤ currentRate/4 := by
    linarith only [heq, mul_nonneg he.le currentRate_pos.le]
  have he1 : ε ≤ 1/4 := by
    apply (mul_le_mul_iff_right₀ currentRate_pos).mp
    nlinarith only [heq, mul_nonneg he.le hF]
  have hc : (2+F*twoLayerBudget)*C ≤ β*currentRate/8 := by
    have h := (div_le_iff₀ currentRate_pos).mp hβc
    change 8*(2+F*twoLayerBudget)*C ≤ β*currentRate at h
    linarith only [h]
  have hc' : ((2-ε)+F*twoLayerBudget)*C ≤ β*currentRate/8 := by
    linarith only [hc, mul_nonneg he.le hC]
  have hma : 0 ≤ mass A := sum_nonneg (fun _ _=>sq_nonneg _)
  have hb : 0 ≤ β := by linarith
  have hpay := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ (4*ε)⁻¹)
  have hcancel : (4*ε)⁻¹*(ε*β*currentRate*mass A) = (β*currentRate/4)*mass A := by
    field_simp [he.ne']
  change _ ≤ (4*ε)⁻¹*(ε*β*currentRate*mass A) at hpay
  rw [hcancel] at hpay
  have h := stationary_selected_curvature_lower hα hα8 j hβd hβ n S hS A m hm he
    (he1.trans (by norm_num))
  have h1 : 0 < 1-ε := by linarith
  apply le_of_mul_le_mul_left _ h1
  have htarget : (1-ε)*((β*currentRate/4)*mass A) ≤ (β*currentRate/4)*mass A :=
    mul_le_of_le_one_left (by positivity [currentRate_pos]) (sub_le_self _ he.le)
  refine htarget.trans (?_ : (β*currentRate/4)*mass A ≤ _)
  apply le_trans _ h
  change _ ≤ (β*(currentRate-ε*F)+(1-ε)*(2/3)-((2-ε)+F*twoLayerBudget)*C)*mass A - _
  nlinarith only [hpay, mul_le_mul_of_nonneg_left hef (mul_nonneg hb hma),
    mul_le_mul_of_nonneg_right hc' hma,
    mul_nonneg (mul_nonneg h1.le (by norm_num : (0:ℝ) ≤ 2/3)) hma,
    mul_nonneg (mul_nonneg hb currentRate_pos.le) hma]

end Mettapedia.QuantumTheory.YangMills.WilsonCurrentStationaryResponse
