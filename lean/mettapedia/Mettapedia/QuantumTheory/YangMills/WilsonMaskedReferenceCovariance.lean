/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.ProbabilityTheory.GaussianGaugeElimination
import Mettapedia.ProbabilityTheory.MaskedPrecision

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

end Mettapedia.QuantumTheory.YangMills.WilsonMaskedReferenceCovariance
