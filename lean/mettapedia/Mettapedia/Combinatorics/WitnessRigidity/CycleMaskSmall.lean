import Mettapedia.Combinatorics.WitnessRigidity.CycleMaskConversion
import Mettapedia.Combinatorics.WitnessRigidity.CycleMaskStirling

/-!
# Ordered block counts and the boundary dimensions
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CycleMask
open Finset OrderedBlocks BlockMobius Equiv
open scoped Classical

variable {I : Type*} [DecidableEq I] [Fintype I]

noncomputable section

open Matrix

def count (n : ℕ) := ∑ p ∈ families (Fin n), p.card.factorial

theorem count_eq (n : ℕ) : count n = T 2 n := by
  simp [count,T,number,ordered,families]

theorem count_step (n : ℕ) :
    count n = 1 + ∑ j ∈ Icc 2 n, n.choose j * count (n-j) := by
  simp_rw [count_eq]
  exact recurrence (by decide) n

theorem small (h : Fintype.card I < 2) : families I = {∅} := by
  ext p
  rw [mem_singleton]
  constructor
  · intro hp
    apply eq_empty_of_forall_notMem
    intro b hb
    have e : 2 ≤ b.card := (block.mp ((member.mp hp).1 hb)).2.2
    exact h.not_ge (e.trans (card_le_univ b))
  rintro rfl
  exact OrderedBlocks.empty

theorem counts : count 0 = 1 ∧ count 1 = 1 := by
  simp [count,small (show Fintype.card (Fin 0) < 2 by simp),
    small (show Fintype.card (Fin 1) < 2 by simp)]

variable {R : Type*} [CommRing R]

theorem zero (X : Matrix (Fin 0) (Fin 0) R) :
    (∑ p ∈ families (Fin 0), (weight p : R) * (masked p X).det) = 1 := by
  rw [← conversion,permanent_isEmpty]

theorem one (X : Matrix (Fin 1) (Fin 1) R) :
    (∑ p ∈ families (Fin 1), (weight p : R) * (masked p X).det) = X 0 0 := by
  rw [← conversion,permanent_unique]
  rfl

end

end Mettapedia.Combinatorics.WitnessRigidity.CycleMask
