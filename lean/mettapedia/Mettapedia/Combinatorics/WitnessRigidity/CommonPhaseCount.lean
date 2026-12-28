import Mettapedia.Combinatorics.WitnessRigidity.CommonPhaseTurns

/-!
# Exact number of nonconstant digit columns up to complementation
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CommonPhase
open Finset InversionBatches SharedNot GateBudget DisjunctionCost NestedCost
open scoped Classical

variable {X Y Z : Type*}

noncomputable section

variable {a b d i j t k : ℕ}

def columns (a b k : ℕ) := ((range k).image (turns a b)).erase ∅

theorem turns_pos (h : jump i a ≤ b) : (turns a b i).Nonempty := by
  cases i with
  | zero => exact ⟨a+1,Nat.lt_succ_self _,h,by simp⟩
  | succ i => exact (separate h).1

theorem different (h : i < j) (hj : jump j a ≤ b) : turns a b i ≠ turns a b j := by
  obtain ⟨t,ht,hn⟩ := (separate (earlier (Nat.succ_le_of_lt h) hj)).2
  exact fun he => hn (turns_anti (Nat.succ_le_of_lt h) (he ▸ ht))

theorem enough (hd : d < k) (h : jump d a ≤ b) : d < (columns a b k).card := by
  rw [← Nat.succ_le_iff,← card_range d.succ]
  apply card_le_card_of_injOn (turns a b)
  · intro i hi
    have hh : i ≤ d := Nat.le_of_lt_succ (mem_range.mp hi)
    exact mem_erase.mpr ⟨(turns_pos (earlier hh h)).ne_empty,
      mem_image_of_mem _ (mem_range.mpr (hh.trans_lt hd))⟩
  intro i hi j hj he
  rcases lt_trichotomy i j with hl|heq|hg
  · exact False.elim (different hl (earlier (Nat.le_of_lt_succ (mem_range.mp hj)) h) he)
  · exact heq
  exact False.elim (different hg (earlier (Nat.le_of_lt_succ (mem_range.mp hi)) h) he.symm)

theorem one_turn (h : ¬ jump (d+1) a ≤ b) {s : ℕ}
    (hs : s ∈ turns a b d) (ht : t ∈ turns a b d) : s = t := by
  rw [jump_iff] at h
  have hp : 0 < 2^d := pow_pos (by decide) _
  have small (v) (hv : v ∈ turns a b d) : v / 2^d = a / 2^d + 1 := by
    have := (Nat.div_lt_div_right hp.ne' hv.2.2).mpr hv.1
    have := Nat.div_le_div_right (c := 2^d) hv.2.1
    omega
  calc
    s = s / 2^d * 2^d := (Nat.div_mul_cancel hs.2.2).symm
    _ = t / 2^d * 2^d := by rw [small s hs,small t ht]
    _ = t := Nat.div_mul_cancel ht.2.2

theorem redundant (h : ¬ jump d a ≤ b) : columns a b k ⊆ (range d).image (turns a b) := by
  intro s hs
  obtain ⟨ne,him⟩ := mem_erase.mp hs
  obtain ⟨i,_,rfl⟩ := mem_image.mp him
  obtain ⟨t,ht⟩ := Set.nonempty_iff_ne_empty.mpr ne
  by_cases hi : i < d
  · exact mem_image_of_mem _ (mem_range.mpr hi)
  cases d with
  | zero => exact False.elim (h (Nat.succ_le_of_lt (ht.1.trans_le ht.2.1)))
  | succ d =>
    have hsub : turns a b i ⊆ turns a b d := turns_anti (by omega)
    refine mem_image.mpr ⟨d,mem_range.mpr (Nat.lt_succ_self d),Set.Subset.antisymm ?_ hsub⟩
    intro w hw
    exact (one_turn h (hsub ht) hw) ▸ ht

theorem count_iff : d < (columns a b k).card ↔ d < k ∧ jump d a ≤ b := by
  constructor
  · intro h
    have hk : (columns a b k).card ≤ k :=
      (card_le_card (erase_subset _ _)).trans (card_image_le.trans (card_range _).le)
    refine ⟨h.trans_le hk,?_⟩
    by_contra hn
    exact (not_le_of_gt h) ((card_le_card (redundant hn)).trans
      (card_image_le.trans (card_range _).le))
  exact fun h => enough h.1 h.2

end

end Mettapedia.Combinatorics.WitnessRigidity.CommonPhase
