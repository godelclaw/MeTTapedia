import Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgradeRecognition

/-!
# Upgrading all original rows in place at square-root additive cost
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w : ℕ}

variable [Fintype I]


theorem finish (h : Recognizes V u) (hn : 2 ≤ Fintype.card I)
    (ha : Repairs V A) (hw : ∀ T ∈ A, T.card ≤ u) :
    ∃ B, V ⊆ B ∧ ArrayCovers B 2 ∧ (∀ T ∈ B, T.card ≤ u) ∧ B.card ≤ V.card+A.card+1 := by
  let B := insert ∅ (V ∪ A)
  have he : Patterns B := by
    refine ⟨?_,?_,fun _ _ _ => ⟨∅,mem_insert_self ..,notMem_empty _,notMem_empty _⟩⟩
    · intro i j _
      obtain ⟨T,ht,hi,hj⟩ := h.meets i j
      exact ⟨_,mem_insert_of_mem (mem_union_left _ ht),hi,hj⟩
    intro i j hij
    obtain ⟨T,ht,hi,hj⟩ := repairs_iff.mp ha i j hij
    exact ⟨_,mem_insert_of_mem ht,hi,hj⟩
  refine ⟨B,fun _ ht => mem_insert_of_mem (mem_union_left _ ht),he.covers hn,?_,
    (card_insert_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)⟩
  intro T ht
  rcases mem_insert.mp ht with rfl|ht
  · simp
  exact (mem_union.mp ht).elim (h.small T) (hw T)

theorem Recognizes.extend (h : Recognizes V u) (hn : 2 ≤ Fintype.card I)
    (hu : 0 < u) (hm : V.card ≤ t^2) :
    ∃ B, V ⊆ B ∧ ArrayCovers B 2 ∧ (∀ T ∈ B, T.card ≤ u) ∧ B.card ≤ V.card+4*t := by
  obtain ⟨A,ha,hw,hc⟩ := repairs_of_code (V := V) univ (rank h) hu
    (by decide : 0 < 2) (t := t) (by rwa [Fintype.card_fin])
    (fun _ _ hd => ⟨mem_univ _,Or.inr (h.distinct hd)⟩)
  rw [card_univ] at hc
  have hb := h.bound hm
  have ht : 0 < t := by
    by_contra! hh
    rw [show t = 0 by omega,zero_mul] at hb
    omega
  have hc' : A.card < 4*t := by
    apply lt_of_mul_lt_mul_right' (a := u)
    have hh : t*(u-1) < t*u := Nat.mul_lt_mul_of_pos_left (by omega) ht
    linarith
  obtain ⟨B,hs,hB,hv,hk⟩ := finish h hn ha hw
  exact ⟨B,hs,hB,hv,by omega⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
