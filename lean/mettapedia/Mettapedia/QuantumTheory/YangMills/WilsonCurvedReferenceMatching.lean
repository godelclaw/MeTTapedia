/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mettapedia.Combinatorics.PolymerGas.Lattice
import Mettapedia.QuantumTheory.YangMills.WilsonMaskedReferenceCovariance
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# Matching supported curved coefficients to the vacuum

A common transport preserves exact endpoint cancellation of the vacuum
coefficients. In a supported coefficient expansion, spare spatial weight
also bounds incidence at every internal read using the endpoint rows.
-/

set_option autoImplicit false
noncomputable section

open Finset
open Matrix

namespace Mettapedia.QuantumTheory.YangMills.WilsonCurvedReferenceMatching

open Mettapedia.Combinatorics.PolymerGas (treeLength dist_le_treeLength)
open WilsonMaskedReferenceCovariance

/-- A vacuum cancellation survives subtracting each vacuum coefficient
transported along the same path for a given endpoint pair. -/
theorem sum_sub_common_transport {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f v : ι → E) (T : E →L[ℝ] E)
    (hf : Summable f) (hv : Summable v) (hz : ∑' i, v i = 0) :
    (∑' i, (f i - T (v i))) = ∑' i, f i := by
  rw [hf.tsum_sub (T.summable hv), ← T.map_tsum hv, hz, map_zero, sub_zero]

/-- A weighted endpoint row pays incidence at an internal read by using
the spare rate along the distance from the endpoint to that read. -/
theorem marked_sum_le_of_endpoint_rows {X ι : Type*} [Fintype X]
    [PseudoMetricSpace X] [DecidableEq X] (labels : X → Finset ι)
    (S : X → ι → Finset X) (m : X → ι → ℝ) (ℓ : X)
    {a σ C : ℝ} (hσ : 0 ≤ σ)
    (hm : ∀ x i, 0 ≤ m x i)
    (hx : ∀ x i, i ∈ labels x → x ∈ S x i)
    (hrow : ∀ x, (∑ i ∈ labels x,
      Real.exp ((a + σ) * ((S x i).card + treeLength (S x i))) * m x i) ≤ C) :
    (∑ x, ∑ i ∈ (labels x).filter (fun i => ℓ ∈ S x i),
      Real.exp (a * ((S x i).card + treeLength (S x i))) * m x i) ≤
      C * ∑ x, Real.exp (-σ * dist x ℓ) := by
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  calc
    _ ≤ ∑ i ∈ (labels x).filter (fun i => ℓ ∈ S x i),
        Real.exp (-σ * dist x ℓ) *
          (Real.exp ((a + σ) * ((S x i).card + treeLength (S x i))) * m x i) := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hi, hℓ⟩ := mem_filter.mp hi
        have hdist : dist x ℓ ≤ (S x i).card + treeLength (S x i) :=
          (dist_le_treeLength (hx x i hi) hℓ).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
        rw [← mul_assoc, ← Real.exp_add]
        apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hm x i)
        nlinarith only [mul_le_mul_of_nonneg_left hdist hσ]
    _ ≤ Real.exp (-σ * dist x ℓ) * C := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ =>
          mul_nonneg (Real.exp_nonneg _) (hm x i)).trans (hrow x)
    _ = _ := mul_comm _ _

/-- The shifted solve retains the aligned current force in addition to
both held-induced force components. -/
theorem current_solve_affine {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (C : Matrix κ ι ℂ) (K P : Matrix κ κ ℂ)
    (hA : IsUnit A) (hS : IsUnit (paddedSchur A B C K P)) (r z : κ → ℂ) :
    ((paddedJoint A B C K P)⁻¹ *ᵥ Sum.elim ((B * (1 - P)) *ᵥ z)
        (P *ᵥ r + (P * K * (1 - P)) *ᵥ z)) ∘ Sum.inr =
      (paddedSchur A B C K P)⁻¹ *ᵥ
        (P *ᵥ r + (P * (K - C * A⁻¹ * B) * (1 - P)) *ᵥ z) := by
  have hheld := current_solve_held A B C K P hA hS z
  rw [current_joint_solve A B C K P hA hS] at hheld
  rw [current_joint_solve A B C K P hA hS, add_sub_assoc]
  simp only [Matrix.mulVec_add, hheld]

end Mettapedia.QuantumTheory.YangMills.WilsonCurvedReferenceMatching
