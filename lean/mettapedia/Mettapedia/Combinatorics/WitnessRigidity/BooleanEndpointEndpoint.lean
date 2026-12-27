import Mettapedia.Combinatorics.WitnessRigidity.BooleanEndpointImbalance
import Mettapedia.Combinatorics.WitnessRigidity.BooleanEndpointWidth

/-!
# Exact endpoint over every field
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BooleanEndpoint
open Finset Matrix PrimitiveRows WideMinors GenericCompletion LaminarMinors AssignmentTrace TightWeights DisjointCosets SharpPairs
open scoped Classical

variable {r a : ℕ} {σ K J I : Type*}

variable [Field K] {m n : ℕ}

theorem choose (large : 3 ≤ r) (ok : (2 : K) ≠ 0 ∨ Odd r) :
    Cube K r (r+1) := by
  obtain ⟨m,rfl⟩ : ∃ m, r = m+3 := ⟨r-3,by omega⟩
  have oneSide : (∑ _ : Fin (m+1), sign K true) = (m:K) + 1 := by simp [sign]
  by_cases live : (m:K) + 1 ≠ 0
  · exact sufficient (fun _ => true) (oneSide.symm ▸ live)
  replace live := not_ne_iff.mp live
  have two : (2:K) ≠ 0 := by
    intro ht
    obtain ⟨k,hk⟩ := ok.resolve_left (not_not.mpr ht)
    have even : m = 2 * (k-1) := by omega
    rw [even] at live
    simp [ht] at live
  apply sufficient (Fin.cons false (fun _ : Fin m => true))
  rw [Fin.sum_univ_succ]
  have neg := eq_neg_of_add_eq_zero_left live
  simp [sign,neg,← neg_add,one_add_one_eq_two,two]

theorem endpoint : Cube K r (r+1) ↔ r = 1 ∨ (3 ≤ r ∧ ((2 : K) ≠ 0 ∨ Odd r)) := by
  constructor
  · intro h
    have pos : 0 < r := by
      obtain ⟨_,⟨i,_⟩,_⟩ := h
      exact Nat.zero_lt_of_lt i.isLt
    have ne : r ≠ 2 := by rintro rfl; exact height_two K h
    exact or_iff_not_imp_left.mpr fun no => ⟨by omega,or_iff_not_imp_left.mpr fun two =>
      odd_of_two (not_ne_iff.mp two) h (by omega)⟩
  rintro (rfl | ⟨large,ok⟩)
  · exact height_one _ _
  exact choose large ok

theorem binary_wide (two : (2:K) = 0) (ha : 2 ≤ a) (wide : a < n) :
    Cube K a n ↔ n = a+1 ∧ Odd a := by
  constructor
  · intro h
    have := width_of_two two h ha
    exact ⟨by omega,odd_of_two two h wide⟩
  rintro ⟨rfl,h⟩
  apply endpoint.mpr
  refine .inr ⟨?_,.inr h⟩
  obtain ⟨k,hk⟩ := h
  omega

end Mettapedia.Combinatorics.WitnessRigidity.BooleanEndpoint
