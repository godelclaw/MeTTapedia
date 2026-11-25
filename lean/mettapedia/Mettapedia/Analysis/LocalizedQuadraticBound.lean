/-
Copyright (c) 2026 Oruzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oruzi
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Bounds for a quadratic row restricted to a set

An absolute contact row with bounded row and column sums charges
an interior square budget and an explicit weighted exterior term.
-/

open Finset
set_option autoImplicit false

namespace Mettapedia.Analysis.LocalizedQuadraticBound

/-- Restrict the first coordinate of the quadratic row to a set,
keeping the exterior column contribution with its actual weights. -/
theorem sum_mul_le_mass_add_exterior {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Finset ι) (K : ι → ι → ℝ) (z : ι → ℝ) {J : ℝ}
    (hK : ∀ i j, 0 ≤ K i j)
    (hrow : ∀ i ∈ B, (∑ j, K i j) ≤ J)
    (hcol : ∀ j ∈ B, (∑ i ∈ B, K i j) ≤ J) :
    (∑ i ∈ B, ∑ j, K i j * (z i * z j)) ≤
      J * (∑ i ∈ B, z i ^ 2) +
        (1 / 2) * (∑ i ∈ B, ∑ j ∈ univ \ B, K i j * z j ^ 2) := by
  have hpair :
      2 * (∑ i ∈ B, ∑ j, K i j * (z i * z j)) ≤
        (∑ i ∈ B, ∑ j, K i j * z i ^ 2) +
          (∑ i ∈ B, ∑ j, K i j * z j ^ 2) := by
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    have h := mul_nonneg (hK i j) (sq_nonneg (z i - z j))
    nlinarith only [h]
  have hfirst : (∑ i ∈ B, ∑ j, K i j * z i ^ 2) ≤ J * (∑ i ∈ B, z i ^ 2) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg (z i))
  have hsecond :
      (∑ i ∈ B, ∑ j ∈ B, K i j * z j ^ 2) ≤ J * (∑ j ∈ B, z j ^ 2) := by
    rw [sum_comm, mul_sum]
    apply sum_le_sum
    intro j hj
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hcol j hj) (sq_nonneg (z j))
  have hsplit :
      (∑ i ∈ B, ∑ j, K i j * z j ^ 2) =
        (∑ i ∈ B, ∑ j ∈ univ \ B, K i j * z j ^ 2) +
        (∑ i ∈ B, ∑ j ∈ B, K i j * z j ^ 2) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    exact (sum_sdiff (subset_univ B)).symm
  linarith only [hpair, hfirst, hsecond, hsplit]

end Mettapedia.Analysis.LocalizedQuadraticBound
