/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.GaussianGaugeElimination
import Mettapedia.ProbabilityTheory.MaskedPrecision
import Mettapedia.Analysis.AffineQuadraticElimination
import Mettapedia.QuantumTheory.YangMills.WilsonMatchedCollar

/-!
# Masked covariance and held forces for a joint reference

The older variables stay free and the current free projection is padded by
identity on its complement. Solving the joint system gives the padded
Schur covariance on current directions. The same inverse acting on the
held force gives the shifted current mean after eliminating the older
force as well.
-/

set_option autoImplicit false
noncomputable section
open Matrix

namespace Mettapedia.QuantumTheory.YangMills.WilsonMaskedReferenceCovariance

open Mettapedia.ProbabilityTheory.GaussianGaugeElimination (inverse_fromBlocks11)
open Mettapedia.ProbabilityTheory.MaskedPrecision (pad)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Pad the inactive current variables by identity and keep all older variables. -/
def paddedJoint (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ)
    (K P : Matrix κ κ ℂ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
  fromBlocks A (B * P) (P * C) (P * K * P + (1 - P))

/-- The current Schur form with the same identity padding. -/
def paddedSchur (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ)
    (K P : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  P * (K - C * A⁻¹ * B) * P + (1 - P)

/-- The diagonal projection for a set of free current coordinates. -/
def freeProjection (D : Finset κ) : Matrix κ κ ℂ :=
  diagonal fun i => if i ∈ D then 1 else 0

theorem paddedJoint_eq_pad (D : Finset κ) (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (C : Matrix κ ι ℂ) (K : Matrix κ κ ℂ) :
    paddedJoint A B C K (freeProjection D) =
      pad (Finset.univ.disjSum D) (fromBlocks A B C K) := by
  ext (i | i) (j | j)
  · simp [pad, paddedJoint]
  · by_cases hj : j ∈ D <;> simp [pad, paddedJoint, freeProjection, mul_diagonal, hj]
  · by_cases hi : i ∈ D <;> simp [pad, paddedJoint, freeProjection, diagonal_mul, hi]
  · by_cases hi : i ∈ D <;> by_cases hj : j ∈ D <;> by_cases hij : i = j <;>
      simp_all [pad, paddedJoint, freeProjection, diagonal_mul, mul_diagonal, one_apply]

private theorem paddedSchur_eq (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ)
    (K P : Matrix κ κ ℂ) :
    P * K * P + (1 - P) - (P * C) * A⁻¹ * (B * P) = paddedSchur A B C K P := by
  unfold paddedSchur
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

/-- The Gaussian determinant separates the older block and padded current block. -/
theorem det_paddedJoint (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ)
    (K P : Matrix κ κ ℂ) (hA : IsUnit A) :
    (paddedJoint A B C K P).det = A.det * (paddedSchur A B C K P).det := by
  let _ := hA.invertible
  rw [paddedJoint, det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, paddedSchur_eq]

/-- Solving with the joint covariance includes the older part of the source. -/
theorem current_joint_solve (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ)
    (K P : Matrix κ κ ℂ) (hA : IsUnit A) (hS : IsUnit (paddedSchur A B C K P))
    (f : ι → ℂ) (g : κ → ℂ) :
    ((paddedJoint A B C K P)⁻¹ *ᵥ Sum.elim f g) ∘ Sum.inr =
      (paddedSchur A B C K P)⁻¹ *ᵥ (g - (P * C * A⁻¹) *ᵥ f) := by
  have he := paddedSchur_eq A B C K P
  rw [paddedJoint, inverse_fromBlocks11 A (B * P) (P * C) _ hA (by rwa [he]), he]
  rw [Matrix.fromBlocks_mulVec]
  have hf : Sum.elim f g ∘ Sum.inl = f := rfl
  have hg : Sum.elim f g ∘ Sum.inr = g := rfl
  funext i
  simp only [hf, hg, Function.comp_apply, Sum.elim_inr, Matrix.neg_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
  abel

/-- A current-only source produces exactly the padded Schur covariance. -/
theorem current_covariance (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ)
    (K P : Matrix κ κ ℂ) (hA : IsUnit A) (hS : IsUnit (paddedSchur A B C K P))
    (g : κ → ℂ) :
    ((paddedJoint A B C K P)⁻¹ *ᵥ Sum.elim 0 g) ∘ Sum.inr =
      (paddedSchur A B C K P)⁻¹ *ᵥ g := by
  simpa using current_joint_solve A B C K P hA hS 0 g

/-- Applying the joint inverse to the force of held current values gives
the same shifted current vector as applying the Schur inverse. The factor
from the common Gaussian scaling can be included in the held vector. -/
theorem current_solve_held (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ)
    (K P : Matrix κ κ ℂ) (hA : IsUnit A) (hS : IsUnit (paddedSchur A B C K P))
    (z : κ → ℂ) :
    ((paddedJoint A B C K P)⁻¹ *ᵥ
      Sum.elim ((B * (1 - P)) *ᵥ z) ((P * K * (1 - P)) *ᵥ z)) ∘ Sum.inr =
      (paddedSchur A B C K P)⁻¹ *ᵥ ((P * (K - C * A⁻¹ * B) * (1 - P)) *ᵥ z) := by
  rw [current_joint_solve A B C K P hA hS]
  have hforce :
      P * K * (1 - P) - (P * C * A⁻¹) * (B * (1 - P)) =
        P * (K - C * A⁻¹ * B) * (1 - P) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, hforce]

section HeldOlderRoots

open StrongCouplingCrossing (Link Plaquette)
open SU2WilsonAveragedBlock (Field)
open SU2WilsonAveragedRooted (Tangent)
open SU2WilsonAveragedRootedHistory (NoiseIndex)
open SU2WilsonAveragedHaarHistory (HistoryTangent)
open SU2WilsonCoordinates (Vector vectorL)
open WilsonDyadicGeometry (doubleIndex)
open WilsonBlockGauge (referenceLift)
open WilsonFlatKineticComparison (countingMass)
open WilsonFlatKineticElimination
open Mettapedia.Analysis.HilbertQuadraticElimination
open scoped Classical

/-- Extend a variation of the free older roots by zero on the held roots. -/
def freeHistoryL {n j : ℕ} (D : Finset (NoiseIndex n j)) :
    (D → Vector) →ₗ[ℝ] HistoryTangent n j where
  toFun a i := if hi : i ∈ D then a ⟨i, hi⟩ else 0
  map_add' a b := by
    funext i
    by_cases hi : i ∈ D <;> simp [hi]
  map_smul' t a := by
    funext i
    by_cases hi : i ∈ D <;> simp [hi]

/-- The exact half-Hessian cost after eliminating the older roots in an
affine fiber. The held profile is the offset of that fiber. -/
def pinnedIncomingQuadratic {n : ℕ} (j : ℕ) (B : Field n)
    (D : Finset (NoiseIndex n j)) (z : HistoryTangent n j) (A : Link 4 n → Vector) : ℝ :=
  let L := noiseRows n j 4 B
  eliminated (L.comp (freeHistoryL D)) (retainedRows n j 4 B A + L z) / 2

/-- The completed prior is supplemented by the exact quadratic cost of
holding the older roots away from their full minimizing profile. -/
theorem pinnedIncomingQuadratic_eq {n : ℕ} (j : ℕ) (B : Field n)
    (D : Finset (NoiseIndex n j)) (z m : HistoryTangent n j) (A : Link 4 n → Vector)
    (hm : noiseRows n j 4 B m =
      -(noiseRows n j 4 B).range.starProjection (retainedRows n j 4 B A)) :
    pinnedIncomingQuadratic j B D z A = generatedQuadratic n j 4 B A +
      eliminated ((noiseRows n j 4 B).comp (freeHistoryL D))
        (noiseRows n j 4 B (z - m)) / 2 := by
  rw [pinnedIncomingQuadratic, eliminated_affine_eq _ _ _ z m hm, generatedQuadratic]
  ring

/-- The same trial shift works for every free mask if the held affine
profile is shifted with it. The entire winding jet is carried by
the matched incoming quadratic. -/
theorem exists_pinnedIncoming_trial_shift {n : ℕ} (j : ℕ) (B : Field n)
    (A A₀ : Link 4 n → Vector) :
    ∃ Δ : HistoryTangent n j, ∀ (D : Finset (NoiseIndex n j)) (z : HistoryTangent n j)
      (w : D → Vector),
      WilsonMatchedCollar.matchedQuadratic j B A A₀ (z + Δ + freeHistoryL D w) =
        ‖rowL n j 4 B (A, z + freeHistoryL D w)‖ ^ 2 / 2 := by
  obtain ⟨Δ, hΔ⟩ := WilsonMatchedCollar.exists_matchedGaussianTranslation j B A A₀
  refine ⟨Δ, fun D z w => ?_⟩
  rw [show z + Δ + freeHistoryL D w = z + freeHistoryL D w + Δ by abel]
  exact hΔ _

/-- The held-profile correction contributes its exact squared residual
to the second response. -/
theorem pinnedIncoming_symmetric_second_eq {n : ℕ} (j : ℕ) (B : Field n)
    (D : Finset (NoiseIndex n j)) (z : HistoryTangent n j)
    (A : Link 4 n → Vector) (t : ℝ) (m : HistoryTangent n j)
    (hm : noiseRows n j 4 B m =
      -(noiseRows n j 4 B).range.starProjection (retainedRows n j 4 B A)) :
    pinnedIncomingQuadratic j B D z (t • A) +
      pinnedIncomingQuadratic j B D z ((-t) • A) - 2 * pinnedIncomingQuadratic j B D z 0 =
      2 * t ^ 2 * generatedQuadratic n j 4 B A +
        t ^ 2 * eliminated ((noiseRows n j 4 B).comp (freeHistoryL D)) (noiseRows n j 4 B m) := by
  let L := noiseRows n j 4 B
  let L' := L.comp (freeHistoryL D)
  let R := retainedRows n j 4 B
  change L m = -L.range.starProjection (R A) at hm
  have h (s : ℝ) : pinnedIncomingQuadratic j B D z (s • A) =
      s ^ 2 * generatedQuadratic n j 4 B A + eliminated L' (L z - s • L m) / 2 := by
    have hs : L (s • m) = -L.range.starProjection (R (s • A)) := by
      simp only [map_smul, hm, smul_neg]
    rw [pinnedIncomingQuadratic_eq j B D z (s • m) (s • A) hs]
    unfold generatedQuadratic
    change eliminated L (R (s • A)) / 2 + eliminated L' (L (z - s • m)) / 2 = _
    rw [map_smul R, eliminated_smul, map_sub L, map_smul L]
    ring
  have hzero := h 0
  simp at hzero
  rw [h t, h (-t), hzero]
  simp only [neg_smul, sub_neg_eq_add, neg_sq]
  have hsecond := eliminated_symmetric_second L' (L z) (L m) t
  change _ = 2 * t ^ 2 * generatedQuadratic n j 4 B A + t ^ 2 * eliminated L' (L m)
  linarith only [hsecond]

/-- Holding older roots preserves the full incoming quadratic lower
bound for the current response. -/
theorem pinnedIncoming_symmetric_second {n : ℕ} (j : ℕ) (B : Field n)
    (D : Finset (NoiseIndex n j)) (z : HistoryTangent n j)
    (A : Link 4 n → Vector) (t : ℝ) :
    2 * t ^ 2 * generatedQuadratic n j 4 B A ≤
      pinnedIncomingQuadratic j B D z (t • A) +
        pinnedIncomingQuadratic j B D z ((-t) • A) -
        2 * pinnedIncomingQuadratic j B D z 0 := by
  obtain ⟨m, hm⟩ := exists_shift (noiseRows n j 4 B) (retainedRows n j 4 B A)
  rw [pinnedIncoming_symmetric_second_eq j B D z A t m hm]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (eliminated_nonneg _ _))

/-- In the actual rooted Wilson tangent, holding any older roots
preserves the flat current reserve with the selected curvature source
and the next soft-block quadratic present. -/
theorem pinnedIncoming_source_reserve (n j : ℕ) (V : Field n)
    (hV : SU2WilsonAssembly.ScaleTwo.totalAction n V = 0)
    (D : Finset (NoiseIndex (doubleIndex n) j)) (z : HistoryTangent (doubleIndex n) j)
    (P : Finset (Plaquette 4 (doubleIndex n))) (a : Tangent n) (r : ℝ)
    {s : ℝ} (hs₀ : 0 ≤ s) (hs : s ≤ 1 / 64) :
    let B := referenceLift V
    let A : Link 4 (doubleIndex n) → Vector := fun e => vectorL (rootJet n a e)
    2 * SU2WilsonAveragedStiffness.uniformConditionalRate 4 * (r ^ 2 * SU2HaarLaplace.coordinateMass a) ≤
      pinnedIncomingQuadratic j B D z (r • A) +
        pinnedIncomingQuadratic j B D z ((-r) • A) - 2 * pinnedIncomingQuadratic j B D z 0 +
        r ^ 2 * (4 * countingMass (rootBlockL n V a) - s * selectedEnergy B P (rootJet n a)) := by
  dsimp only
  have h := generated_conditional_coercivity_tilted (α := 4) (δ := 4)
    (by norm_num) (by norm_num) hs₀ hs n j V hV P a
  have hscale := mul_le_mul_of_nonneg_left h (sq_nonneg r)
  have hmask := pinnedIncoming_symmetric_second j (referenceLift V) D z
    (fun e => vectorL (rootJet n a e)) r
  nlinarith only [hscale, hmask]

end HeldOlderRoots

end Mettapedia.QuantumTheory.YangMills.WilsonMaskedReferenceCovariance
