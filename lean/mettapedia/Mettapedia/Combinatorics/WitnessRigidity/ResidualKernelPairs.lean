import Mettapedia.Combinatorics.WitnessRigidity.ResidualKernelTest

/-!
# The forced rank losses for pairs in characteristic three
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ResidualKernel
open Matrix Finset EdgeRank SubsetTest Equiv
open scoped Classical

variable {K V D R : Type*} [Field K] [Fintype V] [DecidableEq V] [Fintype D]
  [DecidableEq D] [CommRing R] {p t d : ℕ}

variable [CharP K 3]

theorem pairs (B : D → V → K) (size : Fintype.card V = 4+Fintype.card D) :
    (matrix 2 B).rank + Fintype.card D ≤ (Fintype.card V).choose 2 := by
  have room : Fintype.card D ≤ Fintype.card (Slice V 2) := by
    rw [SubsetTest.size,Nat.choose_two_right]
    have h : 2 * Fintype.card D ≤ Fintype.card V * (Fintype.card V - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le room
  exact distinct B size a (CharP.cast_eq_zero K 3)

theorem ten (B : Fin 6 → Fin 10 → K) : (matrix 2 B).rank ≤ 39 := by
  have h := pairs B (by simp)
  rw [Fintype.card_fin,Fintype.card_fin,show Nat.choose 10 2 = 45 by decide] at h
  omega

theorem twelve (B : Fin 8 → Fin 12 → K) : (matrix 2 B).rank ≤ 58 := by
  have h := pairs B (by simp)
  rw [Fintype.card_fin,Fintype.card_fin,show Nat.choose 12 2 = 66 by decide] at h
  omega

omit [CharP K 3] in
theorem border_test (e : Frame V t d) (B : Fin d → V → K)
    {T : Type*} [Fintype T] (h : Border T (signValue K (Y := V))) :
    (matrix t B).rank ≤ Fintype.card T * (2*t).choose t := by
  rw [← identification e B]
  exact h.linear_bound _ (weighted e (pad e B))

end Mettapedia.Combinatorics.WitnessRigidity.ResidualKernel
