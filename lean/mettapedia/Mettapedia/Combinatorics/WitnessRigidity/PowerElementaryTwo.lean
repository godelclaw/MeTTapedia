import Mettapedia.Combinatorics.WitnessRigidity.PowerElementaryCompression

/-!
# The rank of a two by two matrix with one zero corner
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PowerElementary
open Finset PrefixRank
open scoped Classical

variable {n m q k r : ℕ}

open Matrix
variable {K : Type*} [Field K]

noncomputable def tick (P : Prop) : ℕ := if P then 1 else 0

theorem tick_iff {P Q : Prop} (h : P ↔ Q) : tick P = tick Q := by rw [h]

theorem rank_pos_of_entry {A B : Type*} [Fintype B] (M : Matrix A B K)
    (a : A) (b : B) (h : M a b ≠ 0) : 1 ≤ M.rank := by
  let r : Fin 1 → A := fun _ => a
  let c : Fin 1 → B := fun _ => b
  have hdet : (M.submatrix r c).det ≠ 0 := by rw [det_fin_one]; exact h
  have le := M.rank_submatrix_le r c
  rwa [rank_of_det_ne_zero hdet,Fintype.card_fin] at le

theorem one_row (M : Matrix Bool Bool K) (h : ∀ b, M true b = 0) : M.rank ≤ 1 := by
  let r : Fin 1 → Bool := fun _ => false
  have eq : (M.submatrix r id).rank = M.rank := by
    apply SwitchCut.sample
    · rintro (_|_) b nz
      · exact ⟨0,rfl⟩
      · exact (nz (h b)).elim
    · exact fun _ b _ => ⟨b,rfl⟩
  rw [← eq]
  simpa using rank_le_card_height (M.submatrix r id)

theorem rank_two (M : Matrix Bool Bool K) (z : M true true = 0)
    (h : M false true ≠ 0) (g : M true false ≠ 0) : M.rank = 2 := by
  let f : Fin 2 → Bool := fun i => decide (i = 1)
  have hdet : (M.submatrix f f).det ≠ 0 := by
    rw [det_fin_two]
    change M false false * M true true - M false true * M true false ≠ 0
    simpa [z] using mul_ne_zero h g
  apply le_antisymm
  · simpa using rank_le_card_height M
  · simpa only [rank_of_det_ne_zero hdet,Fintype.card_fin] using M.rank_submatrix_le f f

theorem two_formula (M : Matrix Bool Bool K) (z : M true true = 0) :
    M.rank = tick (M true false ≠ 0) + tick (M false true ≠ 0) +
      tick (M true false = 0 ∧ M false true = 0 ∧ M false false ≠ 0) := by
  by_cases a : M true false = 0
  · have le := one_row M (by rintro (_|_); exact a; exact z)
    by_cases b : M false true = 0
    · by_cases c : M false false = 0
      · have eq : M = 0 := by
          ext i j
          cases i <;> cases j <;> simp [a,b,c,z]
        simp [eq,tick]
      · have := rank_pos_of_entry M _ _ c
        simp [a,b,c,tick]
        omega
    · have := rank_pos_of_entry M _ _ b
      simp [a,b,tick]
      omega
  · by_cases b : M false true = 0
    · have le := one_row Mᵀ (by rintro (_|_); exact b; exact z)
      rw [rank_transpose] at le
      have := rank_pos_of_entry M _ _ a
      simp [a,b,tick]
      omega
    · simp [a,b,tick,rank_two M z b a]

end Mettapedia.Combinatorics.WitnessRigidity.PowerElementary
