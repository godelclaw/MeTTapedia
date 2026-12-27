import Mettapedia.Combinatorics.WitnessRigidity.SchurRepeatPuncture

/-!
# Equality forces exact ranks on every repeated direction
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SchurCode
open Finset Submodule Module
open scoped Classical
noncomputable section

variable {I : Type*} {A B C D E H S T U : Code I} {x y z f g w v l r : I → ℚ}
variable {s t u : Finset I} {i j k o : I}
variable [Fintype I]

omit [Fintype I] in
theorem left_sub (one : 1 ∈ B) (A : Code I) : A ≤ A*B :=
  fun _ m => by simpa only [mul_one] using mul_mem_mul m one

omit [Fintype I] in
theorem right_sub (one : 1 ∈ A) (B : Code I) : B ≤ A*B :=
  fun _ m => by simpa only [one_mul] using mul_mem_mul one m

omit [Fintype I] in
theorem Orth.remove (h : Orth w s (A*B) C) (one : 1 ∈ A) : Orth w s B C :=
  h.sub (right_sub one B) le_rfl

theorem Shortest.local_ranks (p : Shortest o w A B C D E)
    (h : Orth w univ (A*H) U) (inc : B*(C*(D*E)) ≤ H*U)
    (left : Connected H) (right : Connected U)
    (tight : Rank H + Rank U = Fintype.card I - 2)
    (hi : i ≠ o) (big : 2 ≤ (Cell A i).card) :
    delta H (Cell A i) + 1 = dim H (Cell A i) ∧
    delta U (Cell A i) + 1 = dim U (Cell A i) ∧
    dim H (Cell A i) + dim U (Cell A i) = (Cell A i).card + 1 := by
  have n : o ∉ Cell A i := fun m => p.a.distinct hi (mem_cell.mp m)
  exact (h.remove p.a.one).rigid p.ne left right ⟨i,cell_self _ _⟩
    ⟨o,mem_compl.mpr n⟩ tight (p.puncture h inc hi big)

theorem dim_of_diff (one : 1 ∈ A) (hi : i ∈ s) (hj : j ∈ s) (ne : ¬Twin A i j) :
    2 ≤ dim A s := by
  have d := (not_twin one).mp ne
  have low := detect_dim d (singleton_subset_iff.mpr hj) hi
  rwa [single (Full.of_one one),card_singleton] at low

theorem twin_of_dim (one : 1 ∈ A) (low : dim A s ≤ 1) (hi : i ∈ s) (hj : j ∈ s) :
    Twin A i j :=
  by_contra fun ne => Nat.not_lt_of_ge low (dim_of_diff one hi hj ne)

theorem cell_many (h : Twin A i j) (ne : i ≠ j) : 2 ≤ (Cell A i).card := by
  have le : ({i,j} : Finset I) ⊆ Cell A i :=
    insert_subset (cell_self _ _) (singleton_subset_iff.mpr (mem_cell.mpr h))
  have cmp := card_le_card le
  rwa [card_eq_two.mpr ⟨i,j,ne,rfl⟩] at cmp

end

end Mettapedia.Combinatorics.WitnessRigidity.SchurCode
