/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentHessianRemainder
import Mettapedia.QuantumTheory.YangMills.WilsonHistoryLocalConfinement
import Mettapedia.QuantumTheory.YangMills.WilsonCurrentSourceGeometry
import Mettapedia.QuantumTheory.YangMills.SU2WilsonAveragedEntropyLocality
import Mettapedia.QuantumTheory.YangMills.WilsonGeneratedRegionalTail

/-!
# Weighted Hessians of regular Wilson histories at curved retention

Each mixed entry uses only factors sharing its two roots. The Haar
Jacobian adds a diagonal term. The resulting finite-range row bound
localizes the positive curved-history Hessian on the actual chart.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open Finset Set
open scoped Classical ContDiff Quaternion Topology

namespace Mettapedia.QuantumTheory.YangMills.WilsonWeightedHistoryHessian

open StrongCouplingCrossing (Plaquette linkAt holonomy)
open SU2WilsonAveragedBlock (Field)
open SU2WilsonAveragedFixedRoot (fixedCost fixedWeight referenceFamily)
open WilsonDyadicGeometry (scaleIndex)
open SU2WilsonAveragedRootedHistory (NoiseIndex)
open SU2WilsonAveragedHaarHistory (HistoryTangent)
open SU2WilsonAveragedRegional (FactorIndex factorSupport card_factorSupport_le fineSupport
  factor_incidence_le fixedCost_eq_sum_factorValue)
open SU2WilsonAveragedResolvent (origin)
open SU2WilsonAveragedPressure (noiseMultiplicity)
open SU2WilsonAveragedEntropyLocality (sum_exp_origins)
open StrongCouplingCrossing (exponentialVolumeBound)
open SU2WilsonCoordinates (Vector expChart quaternion haarPotential
  contDiffAt_haarPotential norm_haarPotential_hessian_le logDomain productJacobian)
open SU2WilsonAveragedSmallFieldHessian (fixedLogHamiltonian fixedChartCost deriv2_ray_at
  exp_neg_fixedLogHamiltonian)
open SU2WilsonAveragedSmallFieldVariance (contDiffAt_logHamiltonian)
open WilsonHistoryLocalConfinement (curvedHessianRate curvedHessianRate_pos
  curvedRegularRadius curvedRegularRadius_pos fixedLogHamiltonian_curved_gap_on_support
  fluctuationPlaquettes referenceFamily_chord_le)
open WilsonCurrentSourceGeometry (factorSupport_distance)
open WilsonCurrentScoreForcing (chartFactor mask mask_apply)
open WilsonCurrentScoreRemainder (analytic_chartFactor factorFourthBudget factorFourthBudget_pos)
open WilsonCurrentHessianRemainder (chartFactor_second_mixed)
open Mettapedia.Analysis.DirectionalTaylor (hessianProbe)
open Mettapedia.ProbabilityTheory.LocalConvexity (mass scale weighted_coercivity
  localWeight localWeight_oscillation)
open Mettapedia.ProbabilityTheory.LogConcave (hessian_comp_linear_apply_on_open)
open WilsonGeneratedRegionalTail (centeredChartPotential contDiff_centeredChartPotential
  abs_centeredChartPotential_mixed_hessian_le centeredTilt_hessian)

/-- Per-coupling majorant for the pair of roots, including the diagonal
Haar contribution. -/
def entryMajorant (n j : ℕ) (i k : NoiseIndex n j) : ℝ :=
  (∑ f : FactorIndex n j, if i ∈ factorSupport n j f ∧ k ∈ factorSupport n j f
    then 2*factorFourthBudget else 0) + if i = k then 64*Real.exp 2 else 0

theorem entryMajorant_nonneg (n j : ℕ) (i k : NoiseIndex n j) : 0 ≤ entryMajorant n j i k := by
  unfold entryMajorant
  exact add_nonneg (sum_nonneg (fun _ _ => ite_nonneg (by positivity [factorFourthBudget_pos]) le_rfl))
    (ite_nonneg (by positivity) le_rfl)

theorem entryMajorant_comm (n j : ℕ) (i k : NoiseIndex n j) :
    entryMajorant n j i k = entryMajorant n j k i := by
  unfold entryMajorant
  simp only [and_comm (a := i ∈ factorSupport n j _), eq_comm (a := i)]

theorem entryMajorant_eq_zero_of_far (n j : ℕ) (i k : NoiseIndex n j)
    (hd : 4 < dist (origin n j i) (origin n j k)) : entryMajorant n j i k = 0 := by
  have hik : i ≠ k := by
    intro h
    subst k
    simp only [dist_self] at hd
    norm_num at hd
  have hf (f : FactorIndex n j) : ¬ (i ∈ factorSupport n j f ∧ k ∈ factorSupport n j f) :=
    fun h => hd.not_ge (factorSupport_distance n j f i k h.1 h.2)
  simp only [entryMajorant, hf, hik, ite_false, sum_const_zero, add_zero]

/-- The row and column bound is independent of volume and history depth. -/
def rowBudget : ℝ := 2*67*33*factorFourthBudget+64*Real.exp 2

theorem rowBudget_pos : 0 < rowBudget := by
  unfold rowBudget
  positivity [factorFourthBudget_pos]

theorem entryMajorant_row_le (n j : ℕ) (i : NoiseIndex n j) :
    (∑ k, entryMajorant n j i k) ≤ rowBudget := by
  let B := 2*factorFourthBudget
  have hB : 0 ≤ B := by dsimp only [B]; positivity [factorFourthBudget_pos]
  unfold entryMajorant rowBudget
  rw [sum_add_distrib]
  have hdiagonal : (∑ k : NoiseIndex n j, if i = k then 64*Real.exp 2 else 0) = 64*Real.exp 2 := by
    simp
  rw [hdiagonal]
  apply add_le_add_left
  change (∑ k : NoiseIndex n j, ∑ f : FactorIndex n j,
    if i ∈ factorSupport n j f ∧ k ∈ factorSupport n j f then B else 0) ≤ _
  rw [sum_comm]
  calc
    _ ≤ ∑ f : FactorIndex n j, if i ∈ factorSupport n j f then 33*B else 0 := by
      apply sum_le_sum
      intro f _
      by_cases hi : i ∈ factorSupport n j f
      · simp only [hi, true_and, ite_true]
        rw [← sum_filter, filter_mem_eq_inter, Finset.univ_inter, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_factorSupport_le n j f) hB
      · simp [hi]
    _ ≤ (67:ℝ)*(33*B) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast factor_incidence_le n j i) (by positivity)
    _ = _ := by dsimp only [B]; ring

theorem entryMajorant_column_le (n j : ℕ) (k : NoiseIndex n j) :
    (∑ i, entryMajorant n j i k) ≤ rowBudget := by
  simpa only [entryMajorant_comm n j k] using entryMajorant_row_le n j k

private theorem norm_mask_single {ι : Type*} [Fintype ι] (S : Finset ι) (i : ι) (u : Vector) :
    ‖mask S (Pi.single i u)‖ = if i ∈ S then ‖u‖ else 0 := by
  have he : mask S (Pi.single i u) = if i ∈ S then Pi.single i u else 0 := by
    funext k
    by_cases h : k = i
    · subst k
      by_cases hi : i ∈ S <;> simp [mask_apply, hi]
    · by_cases hi : i ∈ S <;> simp [mask_apply, hi, Pi.single_eq_of_ne h]
  rw [he]
  split_ifs <;> simp only [Pi.norm_single, norm_zero]

private theorem haarHessian (n j : ℕ) (B Y Z : HistoryTangent n j)
    (hB : ∀ i, ‖B i‖ < Real.pi) :
    fderiv ℝ (fderiv ℝ (fun x : HistoryTangent n j => ∑ i, haarPotential (x i))) B Y Z =
      ∑ i, fderiv ℝ (fderiv ℝ haarPotential) (B i) (Y i) (Z i) := by
  let L (i : NoiseIndex n j) : HistoryTangent n j →L[ℝ] Vector := ContinuousLinearMap.proj i
  have hH : ContDiffOn ℝ 2 haarPotential (Metric.ball 0 Real.pi) := by
    intro x hx
    have hn : ‖x‖ < Real.pi := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    exact ((contDiffAt_haarPotential hn).of_le (by simp)).contDiffWithinAt
  have hd (i : NoiseIndex n j) : ContDiffAt ℝ 2 (fun x => haarPotential (L i x)) B :=
    ContDiffAt.comp (g := haarPotential) B ((contDiffAt_haarPotential (hB i)).of_le (by simp))
      (L i).contDiff.contDiffAt
  have h := iteratedFDeriv_fun_sum_apply (x := B) (fun i (_ : i ∈ (Finset.univ : Finset (NoiseIndex n j))) => hd i)
  have he := congrArg (fun T : HistoryTangent n j [×2]→L[ℝ] ℝ => T ![Y,Z]) h
  have hf : fderiv ℝ (fderiv ℝ (fun x : HistoryTangent n j => ∑ i, haarPotential (x i))) B Y Z =
      ∑ i : NoiseIndex n j, fderiv ℝ (fderiv ℝ (fun x => haarPotential (L i x))) B Y Z := by
    simpa only [L, ContinuousLinearMap.proj_apply, _root_.sum_apply, iteratedFDeriv_two_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] using he
  rw [hf]
  apply sum_congr rfl
  intro i _
  exact hessian_comp_linear_apply_on_open haarPotential (L i) Metric.isOpen_ball hH B Y Z
    (by simpa only [L, ContinuousLinearMap.proj_apply, Metric.mem_ball, dist_zero_right] using hB i)

/-- The actual log cost splits into the Hessians of its Wilson and
normalized kernel factors and the one-root Haar contacts. -/
theorem fixedLogHamiltonian_hessian_sum (n j : ℕ) (β α : ℝ) (V : Field n)
    (B Y Z : HistoryTangent n j) (hB : ∀ i, ‖B i‖ < Real.pi) :
    fderiv ℝ (fderiv ℝ (fixedLogHamiltonian n j β α V)) B Y Z =
      (∑ f : FactorIndex n j, hessianProbe (chartFactor n j β α V f) Y Z B) +
      ∑ i, fderiv ℝ (fderiv ℝ haarPotential) (B i) (Y i) (Z i) := by
  let F := fixedChartCost n j β α V
  let G (x : HistoryTangent n j) : ℝ := ∑ i, haarPotential (x i)
  have hF : ContDiffAt ℝ 2 F B := ((WilsonHaarCompensation.contDiff_fixedChartCost n j β α V).of_le
    (by simp)).contDiffAt
  have hG : ContDiffAt ℝ 2 G B := ContDiffAt.sum (fun i _ =>
    ContDiffAt.comp (g := haarPotential) B ((contDiffAt_haarPotential (hB i)).of_le (by simp))
      (contDiff_apply ℝ (fun _ => Vector) i).contDiffAt)
  have he := congrArg (fun T : HistoryTangent n j [×2]→L[ℝ] ℝ => T ![Y,Z])
    (iteratedFDeriv_add_apply hF hG : iteratedFDeriv ℝ 2 (F+G) B = _)
  change fderiv ℝ (fderiv ℝ (F+G)) B Y Z = _
  rw [show fderiv ℝ (fderiv ℝ (F+G)) B Y Z =
    fderiv ℝ (fderiv ℝ F) B Y Z + fderiv ℝ (fderiv ℝ G) B Y Z by
      simpa only [_root_.add_apply, iteratedFDeriv_two_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one] using he]
  rw [haarHessian n j B Y Z hB]
  congr 1
  have hsum : F = fun x => ∑ f : FactorIndex n j, chartFactor n j β α V f x :=
    funext (fun x => fixedCost_eq_sum_factorValue n j β α V (fun i => expChart (x i)))
  rw [hsum]
  exact WilsonHaarCompensation.hessian_sum _ (fun f => (analytic_chartFactor n j β α V f).of_le (by simp)) B Y Z

theorem abs_fixedLogHamiltonian_entry_le (n j : ℕ) {β α : ℝ}
    (hα0 : 0 ≤ α) (hα8 : α ≤ 8) (hβ : 1 ≤ β) (V : Field n) (B : HistoryTangent n j)
    (hB : ∀ i, ‖B i‖ ≤ (1/66:ℝ)) (i k : NoiseIndex n j) (u v : Vector) :
    |fderiv ℝ (fderiv ℝ (fixedLogHamiltonian n j β α V)) B (Pi.single i u) (Pi.single k v)| ≤
      β*entryMajorant n j i k*‖u‖*‖v‖ := by
  let Y : HistoryTangent n j := Pi.single i u
  let Z : HistoryTangent n j := Pi.single k v
  let a (f : FactorIndex n j) : ℝ := if i ∈ factorSupport n j f ∧ k ∈ factorSupport n j f
    then 2*factorFourthBudget else 0
  let J := if i = k then 64*Real.exp 2 else 0
  have hf (f : FactorIndex n j) : |hessianProbe (chartFactor n j β α V f) Y Z B| ≤ β*a f*‖u‖*‖v‖ := by
    have h := chartFactor_second_mixed n j hα0 hα8 hβ V f B Y Z (fun i _ => hB i)
    simp only [Y, Z, norm_mask_single] at h
    by_cases hi : i ∈ factorSupport n j f <;> by_cases hk : k ∈ factorSupport n j f
    all_goals simp [a, hi, hk] at h ⊢
    · exact h.trans_eq (by ring)
    all_goals exact h
  have hJ : |∑ l, fderiv ℝ (fderiv ℝ haarPotential) (B l) (Y l) (Z l)| ≤ β*J*‖u‖*‖v‖ := by
    rw [sum_eq_single i]
    · by_cases hik : i = k
      · subst k
        simp only [Y, Z, Pi.single_eq_same, J, ite_true]
        have hn := (norm_haarPotential_hessian_le ((hB i).trans (by norm_num))).trans
          (le_mul_of_one_le_left (by positivity) hβ)
        have h := (iteratedFDeriv ℝ 2 haarPotential (B i)).le_of_opNorm_le hn ![u,v]
        simpa only [iteratedFDeriv_two_apply, Real.norm_eq_abs, Fin.prod_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc] using h
      · simp [J, hik, Y, Z]
    · intro l _ hl
      simp [Y, Pi.single_eq_of_ne hl]
    · simp
  have hp (l : NoiseIndex n j) : ‖B l‖ < Real.pi := (hB l).trans_lt (by linarith [Real.two_le_pi])
  change |fderiv ℝ (fderiv ℝ (fixedLogHamiltonian n j β α V)) B Y Z| ≤ _
  rw [fixedLogHamiltonian_hessian_sum n j β α V B Y Z hp]
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun f _ => hf f))) hJ).trans_eq (by
      change (∑ f, β*a f*‖u‖*‖v‖)+β*J*‖u‖*‖v‖ = β*((∑ f, a f)+J)*‖u‖*‖v‖
      simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]))

/-- A changed field at root `k` affects the force at `i` through the
same mixed-entry majorant as the Hessian. -/
theorem fixedLogHamiltonian_spike_force_difference_le (n j : ℕ) {α β : ℝ}
    (hα : 0 ≤ α) (hα8 : α ≤ 8) (hβ : 1 ≤ β) (V : Field n)
    (B C : HistoryTangent n j) (hB : ∀ i, ‖B i‖ ≤ (1/66:ℝ))
    (hC : ∀ i, ‖C i‖ ≤ (1/66:ℝ))
    (i : NoiseIndex n j) (u : Vector) :
    |fderiv ℝ (fixedLogHamiltonian n j β α V) C (Pi.single i u) -
      fderiv ℝ (fixedLogHamiltonian n j β α V) B (Pi.single i u)| ≤
      β*(∑ k, entryMajorant n j k i*‖C k-B k‖)*‖u‖ := by
  let H := fixedLogHamiltonian n j β α V
  let A := C-B
  let U : HistoryTangent n j := Pi.single i u
  let f (t : ℝ) := fderiv ℝ H (B+t • A) U
  have hX (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (k : NoiseIndex n j) :
      ‖(B+t • A) k‖ ≤ (1/66:ℝ) := by
    exact Mettapedia.ProbabilityTheory.LogConcave.norm_affine_segment_le (hB k) (hC k) ht
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt f (fderiv ℝ (fderiv ℝ H) (B+t • A) A U) t := by
    have hH := contDiffAt_logHamiltonian n j β α V (B+t • A)
      (by norm_num : 0 ≤ (1/66:ℝ)) le_rfl (hX t ht)
    have hc : ContDiffAt ℝ 1 (fderiv ℝ H) (B+t • A) :=
      hH.fderiv_right (by norm_num)
    have h := (hc.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const A).const_add B)
    simpa only [f, Function.comp_apply, id_eq, one_smul, ContinuousLinearMap.map_zero, add_zero] using
      h.clm_apply (hasDerivAt_const t U)
  have hb (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      ‖fderiv ℝ (fderiv ℝ H) (B+t • A) A U‖ ≤
        β*(∑ k, entryMajorant n j k i*‖C k-B k‖)*‖u‖ := by
    rw [Real.norm_eq_abs]
    have he : fderiv ℝ (fderiv ℝ H) (B+t • A) A U =
        ∑ k, fderiv ℝ (fderiv ℝ H) (B+t • A) (Pi.single k (A k)) U := by
      have ha := congrArg (fun a : HistoryTangent n j =>
        fderiv ℝ (fderiv ℝ H) (B+t • A) a U) (Finset.univ_sum_single A).symm
      simpa only [map_sum, _root_.sum_apply] using ha
    rw [he]
    apply (abs_sum_le_sum_abs _ _).trans
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply sum_le_sum
    intro k _
    exact (abs_fixedLogHamiltonian_entry_le n j hα hα8 hβ V (B+t • A)
      (hX t (Ico_subset_Icc_self ht)) k i (A k) u).trans_eq (by
        change β*entryMajorant n j k i*‖C k-B k‖*‖u‖ = _
        ring)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hd t ht).hasDerivWithinAt) hb
  simpa only [f, A, U, H, one_smul, zero_smul, add_zero, add_comm B (C-B), sub_add_cancel,
    Real.norm_eq_abs] using h

theorem fixedLogHamiltonian_spike_force_eq_of_local_agreement (n j : ℕ) {α β : ℝ}
    (hα : 0 ≤ α) (hα8 : α ≤ 8) (hβ : 1 ≤ β) (V : Field n)
    (B C : HistoryTangent n j) (hB : ∀ i, ‖B i‖ ≤ (1/66:ℝ))
    (hC : ∀ i, ‖C i‖ ≤ (1/66:ℝ))
    (i : NoiseIndex n j) (u : Vector)
    (he : ∀ k, dist (origin n j k) (origin n j i) ≤ 4 → C k = B k) :
    fderiv ℝ (fixedLogHamiltonian n j β α V) C (Pi.single i u) =
      fderiv ℝ (fixedLogHamiltonian n j β α V) B (Pi.single i u) := by
  have h := fixedLogHamiltonian_spike_force_difference_le n j hα hα8 hβ V B C hB hC i u
  have hz (k : NoiseIndex n j) : entryMajorant n j k i*‖C k-B k‖ = 0 := by
    by_cases hk : dist (origin n j k) (origin n j i) ≤ 4
    · rw [he k hk, sub_self, norm_zero, mul_zero]
    · rw [entryMajorant_eq_zero_of_far n j k i (lt_of_not_ge hk), zero_mul]
  simp only [hz, sum_const_zero, mul_zero, zero_mul, abs_nonpos_iff, sub_eq_zero] at h
  exact h


/-- Fixed-depth localization rate. The factor row bound and the positive
curved-history gap determine it before the volume and retained field. -/
def weightRate (α : ℝ) (j : ℕ) : ℝ := min (1/16) (curvedHessianRate α j/(32*rowBudget))

theorem weightRate_pos {α : ℝ} (hα : 0 < α) (j : ℕ) : 0 < weightRate α j :=
  lt_min (by norm_num) (div_pos (curvedHessianRate_pos hα j) (by positivity [rowBudget_pos]))

def rootWeight (α : ℝ) (n j : ℕ) (o i : NoiseIndex n j) : ℝ :=
  localWeight (weightRate α j) (origin n j o) (origin n j i)

theorem rootWeight_self (α : ℝ) (n j : ℕ) (o : NoiseIndex n j) : rootWeight α n j o o = 1 := by
  simp [rootWeight, localWeight]

theorem rootWeight_pos (α : ℝ) (n j : ℕ) (o i : NoiseIndex n j) : 0 < rootWeight α n j o i :=
  Real.exp_pos _

theorem rootWeight_le_one {α : ℝ} (hα : 0 < α) (n j : ℕ) (o i : NoiseIndex n j) :
    rootWeight α n j o i ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (weightRate_pos hα j).le) dist_nonneg)

theorem sum_rootWeight_sq_le {α : ℝ} (hα : 0 < α) (n j : ℕ) (o : NoiseIndex n j) :
    (∑ i, (rootWeight α n j o i)^2) ≤ (noiseMultiplicity j:ℝ)*exponentialVolumeBound 4 (2*weightRate α j) := by
  have h (i : NoiseIndex n j) : (rootWeight α n j o i)^2 =
      Real.exp (-(2*weightRate α j)*dist (origin n j o) (origin n j i)) := by
    rw [rootWeight, localWeight, pow_two, ← Real.exp_add]
    congr 1
    ring
  simp_rw [h]
  exact sum_exp_origins (by positivity [weightRate_pos hα j]) n j (origin n j o)

theorem curvedRegularRadius_le (α : ℝ) (j : ℕ) : curvedRegularRadius α j ≤ 1/66 :=
  (min_le_left (1/128:ℝ) _).trans (by norm_num)

/-- The weighted Hessian retains its reserve on directions supported in
`S` using the inherited curvature bound only on faces that read `S`. -/
theorem fixedLogHamiltonian_weighted_curved_gap_at_on_support {α β : ℝ}
    (hα : 0 < α) (hα8 : α ≤ 8)
    (n j : ℕ) (hβ : 1 ≤ β)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α j ≤ β)
    (V : Field n) (S : Finset (NoiseIndex n j)) (B A : HistoryTangent n j)
    (hA : ∀ i ∉ S, A i = 0)
    (hB : ∀ i, ‖B i‖ ≤ curvedRegularRadius α j)
    (hV : ∀ p : Plaquette 4 (scaleIndex n (j+1)), p ∉ fluctuationPlaquettes n j →
      (∃ i ∈ S, i ∈ fineSupport n j p) →
      ‖quaternion (holonomy (fun i => referenceFamily n V (j+1) (linkAt p i))) - 1‖ ≤
        curvedHessianRate α j/1728) (o : StrongCouplingCrossing.Link 4 n)
    {η : ℝ} (hη : 0≤η) (hηrate : η≤weightRate α j) :
    let w (i : NoiseIndex n j) := localWeight η o (origin n j i)
    (β*curvedHessianRate α j/4)*mass (scale w A) ≤
      fderiv ℝ (fderiv ℝ (fixedLogHamiltonian n j β α V)) B A (scale (fun i => (w i)^2) A) := by
  intro w
  let H := fixedLogHamiltonian n j β α V
  let γ := curvedHessianRate α j
  let a (i k : NoiseIndex n j) := β*entryMajorant n j i k
  have hβ0 : 0 ≤ β := by linarith
  have hηsmall : η ≤ 1/16 := hηrate.trans (min_le_left _ _)
  have hR := curvedRegularRadius_le α j
  have hBsmall (i : NoiseIndex n j) : ‖B i‖ ≤ (1/66:ℝ) := (hB i).trans hR
  have hH : ContDiffAt ℝ 2 H B := contDiffAt_logHamiltonian n j β α V B
    (curvedRegularRadius_pos hα j).le hR hB
  have hlow : (β*γ/2)*mass (scale w A) ≤ fderiv ℝ (fderiv ℝ H) B (scale w A) (scale w A) := by
    have hzero (i : NoiseIndex n j) (hi : i ∉ S) : scale w A i = 0 := by
      simp [scale, hA i hi]
    have h := fixedLogHamiltonian_curved_gap_on_support hα j hthermal n V S B (scale w A)
      hzero hB hV
    rw [deriv2_ray_at hH] at h
    exact h
  have hosc (i k : NoiseIndex n j) (hk : a i k ≠ 0) : |w i-w k| ≤ (8*η)*w k := by
    have hd : dist (origin n j i) (origin n j k) ≤ 4 := by
      by_contra! hd
      exact hk (by simp only [a, entryMajorant_eq_zero_of_far n j i k hd, mul_zero])
    have h := localWeight_oscillation hη (show η*4 ≤ 1 by linarith only [hηsmall])
      o (origin n j i) (origin n j k) hd
    change |w i-w k| ≤ (2*η*4)*w k at h
    exact h.trans_eq (by ring)
  have hbudget : 8*η*rowBudget ≤ γ/4 := by
    have hr : η ≤ γ/(32*rowBudget) := hηrate.trans (min_le_right _ _)
    have hm := (le_div_iff₀ (by positivity [rowBudget_pos] : 0 < 32*rowBudget)).mp hr
    linarith only [hm]
  have h := weighted_coercivity (fderiv ℝ (fderiv ℝ H) B) a w A
    (fun i k => mul_nonneg hβ0 (entryMajorant_nonneg n j i k)) (fun i => by dsimp only [w,localWeight]; positivity)
    (by positivity : 0 ≤ 8*η)
    (fun i => by simpa only [a, ← mul_sum] using
      mul_le_mul_of_nonneg_left (entryMajorant_row_le n j i) hβ0)
    (fun k => by simpa only [a, ← mul_sum] using
      mul_le_mul_of_nonneg_left (entryMajorant_column_le n j k) hβ0)
    (fun i k => abs_fixedLogHamiltonian_entry_le n j hα.le hα8 hβ V B hBsmall i k (A i) (A k))
    hosc hlow
  have hsym := hH.isSymmSndFDerivAt (by norm_num)
  rw [hsym.eq (scale (fun i => (w i)^2) A) A] at h
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun _ _ => sq_nonneg _))
  nlinarith only [mul_le_mul_of_nonneg_left hbudget hβ0]

/-- The weighted Hessian under a common retained curvature threshold. -/
theorem fixedLogHamiltonian_weighted_curved_gap_at {α β : ℝ} (hα : 0 < α) (hα8 : α ≤ 8)
    (n j : ℕ) (hβ : 1 ≤ β)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α j ≤ β)
    (V : Field n) (B A : HistoryTangent n j)
    (hB : ∀ i, ‖B i‖ ≤ curvedRegularRadius α j)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤
      curvedHessianRate α j/1728) (o : StrongCouplingCrossing.Link 4 n)
    {η : ℝ} (hη : 0≤η) (hηrate : η≤weightRate α j) :
    let w (i : NoiseIndex n j) := localWeight η o (origin n j i)
    (β*curvedHessianRate α j/4)*mass (scale w A) ≤
      fderiv ℝ (fderiv ℝ (fixedLogHamiltonian n j β α V)) B A (scale (fun i => (w i)^2) A) :=
  fixedLogHamiltonian_weighted_curved_gap_at_on_support hα hα8 n j hβ hthermal V univ B A
    (by simp) hB (fun p _ _ => referenceFamily_chord_le n V
      (div_nonneg (curvedHessianRate_pos hα j).le (by norm_num)) hV (j+1) p) o hη hηrate

/-- The mixed weighted form of the actual normalized log Hamiltonian
retains a positive reserve at curved retained fields. -/
theorem fixedLogHamiltonian_weighted_curved_gap {α β : ℝ} (hα : 0 < α) (hα8 : α ≤ 8)
    (n j : ℕ) (hβ : 1 ≤ β)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α j ≤ β)
    (V : Field n) (B A : HistoryTangent n j)
    (hB : ∀ i, ‖B i‖ ≤ curvedRegularRadius α j)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤
      curvedHessianRate α j/1728) (o : NoiseIndex n j) :
    let w := rootWeight α n j o
    (β*curvedHessianRate α j/4)*mass (scale w A) ≤
      fderiv ℝ (fderiv ℝ (fixedLogHamiltonian n j β α V)) B A (scale (fun i => (w i)^2) A) :=
  fixedLogHamiltonian_weighted_curved_gap_at hα hα8 n j hβ hthermal V B A hB hV (origin n j o)
    (weightRate_pos hα j).le le_rfl

/-- A source tilted full history, in logarithmic coordinates with its
product Haar Jacobian included. -/
def tiltedLogHamiltonian (n j : ℕ) (β α t : ℝ) (V : Field n) (T : Finset (NoiseIndex n j))
    (b : HistoryTangent n j) : HistoryTangent n j → ℝ :=
  fixedLogHamiltonian n j β α V - (β*t) • centeredChartPotential T b

theorem exp_neg_tiltedLogHamiltonian {n j : ℕ} (β α t : ℝ) (V : Field n)
    (T : Finset (NoiseIndex n j)) (b B : HistoryTangent n j) (hB : B ∈ logDomain (NoiseIndex n j)) :
    Real.exp (-tiltedLogHamiltonian n j β α t V T b B) =
      productJacobian B*fixedWeight n j β α V (fun i => expChart (B i)) *
        Real.exp (β*t*centeredChartPotential T b B) := by
  change Real.exp (-(fixedLogHamiltonian n j β α V B-β*t*centeredChartPotential T b B)) = _
  rw [neg_sub, sub_eq_add_neg, add_comm, Real.exp_add, exp_neg_fixedLogHamiltonian β α V B hB]

/-- The one-root centered source retains a positive weighted gap. The
bound is independent of the number of selected roots. -/
theorem tiltedLogHamiltonian_weighted_gap {α β t : ℝ} (hα : 0 < α) (hα8 : α ≤ 8)
    (n j : ℕ) (hβ : 1 ≤ β)
    (hthermal : 4*(4194304+64*Real.exp 2)/curvedHessianRate α j ≤ β)
    (V : Field n) (B A : HistoryTangent n j)
    (hB : ∀ i, ‖B i‖ ≤ curvedRegularRadius α j)
    (hV : ∀ p : Plaquette 4 n, ‖quaternion (holonomy (fun i => V (linkAt p i))) - 1‖ ≤
      curvedHessianRate α j/1728) (o : NoiseIndex n j)
    (T : Finset (NoiseIndex n j)) (b : HistoryTangent n j)
    (ht : 0 ≤ t) (ht' : t ≤ curvedHessianRate α j/(8*Real.exp (curvedRegularRadius α j))) :
    let w := rootWeight α n j o
    (β*curvedHessianRate α j/8)*mass (scale w A) ≤
      fderiv ℝ (fderiv ℝ (tiltedLogHamiltonian n j β α t V T b)) B A (scale (fun i => (w i)^2) A) := by
  intro w
  let r := curvedRegularRadius α j
  let γ := curvedHessianRate α j
  let H := fixedLogHamiltonian n j β α V
  let Y := scale (fun i => (w i)^2) A
  let M := mass (scale w A)
  have hβ0 : 0 ≤ β := by linarith
  have hM : 0 ≤ M := sum_nonneg (fun _ _ => sq_nonneg _)
  have hH : ContDiffAt ℝ 2 H B := contDiffAt_logHamiltonian n j β α V B
    (curvedRegularRadius_pos hα j).le (curvedRegularRadius_le α j) hB
  have hbase : (β*γ/4)*M ≤ fderiv ℝ (fderiv ℝ H) B A Y :=
    fixedLogHamiltonian_weighted_curved_gap hα hα8 n j hβ hthermal V B A hB hV o
  have hsum : (∑ i ∈ T, ‖A i‖*‖Y i‖) ≤ M := by
    have h₁ (i : NoiseIndex n j) : ‖A i‖*‖Y i‖ = ‖scale w A i‖^2 := by
      simp only [Y, scale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (w i)), mul_pow, sq_abs]
      ring
    simp_rw [h₁]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hS := (abs_le.mp (abs_centeredChartPotential_mixed_hessian_le T b B A Y (fun i _ => hB i))).2
  have hSource : fderiv ℝ (fderiv ℝ (centeredChartPotential T b)) B A Y ≤ Real.exp r*M :=
    hS.trans (mul_le_mul_of_nonneg_left hsum (Real.exp_pos r).le)
  have hcost : β*t*fderiv ℝ (fderiv ℝ (centeredChartPotential T b)) B A Y ≤ (β*γ/8)*M := by
    have h := (le_div_iff₀ (by positivity : 0 < 8*Real.exp r)).mp ht'
    refine (mul_le_mul_of_nonneg_left hSource (mul_nonneg hβ0 ht)).trans ?_
    have hb : β*t*Real.exp r ≤ β*γ/8 := by
      nlinarith only [mul_le_mul_of_nonneg_left h hβ0]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb hM
  change (β*γ/8)*M ≤ fderiv ℝ (fderiv ℝ (H-(β*t) • centeredChartPotential T b)) B A Y
  rw [centeredTilt_hessian T b B A Y H hH]
  linarith only [hbase, hcost]

end Mettapedia.QuantumTheory.YangMills.WilsonWeightedHistoryHessian
