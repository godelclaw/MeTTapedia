import Mettapedia.Combinatorics.WitnessRigidity.SignProductRank

/-!
# A three-dimensional first span and three two-dimensional remaining spans
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SignProduct
open Finset CubicCone
open scoped Classical

variable {I : Type*} [Fintype I]

open Matrix Submodule

theorem upper_first : localRank exampleMatrix 0 ≤ 3 := by
  let b : Fin 3 → Word := ![w,sign,v]
  let S := span ℚ (Set.range b)
  have hw : w ∈ S := subset_span ⟨0,rfl⟩
  have hs : sign ∈ S := subset_span ⟨1,rfl⟩
  have hv : v ∈ S := subset_span ⟨2,rfl⟩
  apply upper b
  intro i
  cases pattern i 0
  · exact hw
  · exact S.add_mem hw hs
  · exact S.sub_mem hw hs
  · exact S.add_mem hv hs
  exact S.sub_mem hv hs

theorem upper_rest (j : Fin 4) (ne : j ≠ 0) : localRank exampleMatrix j ≤ 2 := by
  let b : Fin 2 → Word := ![w,sign]
  let S := span ℚ (Set.range b)
  have hw : w ∈ S := subset_span ⟨0,rfl⟩
  have hs : sign ∈ S := subset_span ⟨1,rfl⟩
  have choices (i : Fin 9) :
      pattern i j = .base ∨ pattern i j = .plus ∨ pattern i j = .minus := by
    fin_cases j
    · exact (ne rfl).elim
    all_goals fin_cases i <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)
  apply upper b
  intro i
  rcases choices i with h|h|h <;> rw [h]
  · exact hw
  · exact S.add_mem hw hs
  exact S.sub_mem hw hs

theorem first_rank : localRank exampleMatrix 0 = 3 := by
  refine le_antisymm upper_first (minor ![0,4,7] ![0,1,2] ?_)
  rw [det_fin_three]
  simp only [submatrix_apply,rows,of_apply,read_matrix]
  decide +kernel

theorem rest_rank (j : Fin 4) (ne : j ≠ 0) : localRank exampleMatrix j = 2 := by
  refine le_antisymm (upper_rest j ne) (minor ![0,7] ![0,1] ?_)
  rw [det_fin_two]
  simp only [submatrix_apply,rows,of_apply,read_matrix]
  fin_cases j
  · exact (ne rfl).elim
  all_goals decide +kernel

/-- All entries are rational and nonzero. The lower bound covers every
finite identity, even with zero entries in arbitrary positions. -/
theorem optimal :
    Identity exampleMatrix ∧
    (∀ m i k, exampleMatrix m i k ≠ 0) ∧
    (∀ j, localRank exampleMatrix j = if j = 0 then 3 else 2) ∧
    (∀ (J : Type) [Fintype J] (A : J → Weights), Identity A → 9 ≤ Fintype.card J) := by
  refine ⟨identity,all_nonzero,?_,fun _ _ _ e => e.minimum⟩
  intro j
  split
  · subst j
    exact first_rank
  exact rest_rank j ‹_›

end Mettapedia.Combinatorics.WitnessRigidity.SignProduct
