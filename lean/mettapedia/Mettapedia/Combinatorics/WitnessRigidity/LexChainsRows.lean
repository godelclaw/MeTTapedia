import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Discrete balance under refinement

If two rows differ by at most one in total, distributing each evenly
over the same number of columns preserves balance across the two rows.
The remainders can be assigned independently.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LexChains
open Finset
open scoped Classical

variable {X Y A B : Type*} {I J : Type} {g : ℕ}

theorem compare_rows (s : Finset X) (p q : X → ℕ)
    (close : ∑ x ∈ s, p x ≤ (∑ x ∈ s, q x) + 1)
    (left : ∀ i ∈ s, ∀ j ∈ s, p i ≤ p j + 1)
    (right : ∀ i ∈ s, ∀ j ∈ s, q i ≤ q j + 1)
    {i j : X} (hi : i ∈ s) (hj : j ∈ s) : p i ≤ q j + 1 := by
  by_contra! h
  have above : (∑ _ ∈ s, (q j + 1)) < ∑ x ∈ s, p x := by
    refine sum_lt_sum (fun x hx => ?_) ⟨i, hi, h⟩
    have := left i hi x hx
    omega
  have below : (∑ x ∈ s, q x) < ∑ _ ∈ s, (q j + 1) :=
    sum_lt_sum (fun x hx => right x hx j hj) ⟨j, hj, Nat.lt_succ_self _⟩
  omega

/-- Balanced allocation truncates as if the capacity were pooled. -/
theorem pooled (s : Finset X) (p : X → ℕ)
    (close : ∀ i ∈ s, ∀ j ∈ s, p i ≤ p j + 1) (k : ℕ) :
    ∑ i ∈ s, min (p i) k = min (∑ i ∈ s, p i) (s.card * k) := by
  by_cases all : ∀ i ∈ s, k ≤ p i
  · have le : ∑ _ ∈ s, k ≤ ∑ i ∈ s, p i := sum_le_sum all
    rw [min_eq_right (by simpa using le)]
    exact (sum_congr rfl fun i hi => min_eq_right (all i hi)).trans (by simp)
  push Not at all
  obtain ⟨j, hj, small⟩ := all
  have low : ∀ i ∈ s, p i ≤ k := fun i hi => (close i hi j hj).trans small
  have le : ∑ i ∈ s, p i ≤ ∑ _ ∈ s, k := sum_le_sum low
  rw [min_eq_left (by simpa using le)]
  exact sum_congr rfl fun i hi => min_eq_left (low i hi)

end Mettapedia.Combinatorics.WitnessRigidity.LexChains
