import Mettapedia.Combinatorics.WitnessRigidity.ArrayCapMissing

/-!
# Exact worst extension for capacity three at every budget
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}


theorem enough [Fintype I] (hv : Recognizes V u) (hn : 2 ≤ Fintype.card I) : 2 ≤ V.card := by
  by_contra! h
  have he (i : I) : column V i = univ := by
    refine eq_of_subset_of_card_le (subset_univ _) ?_
    have := hv.positive i
    rw [card_univ,Fintype.card_coe]
    omega
  have hh : 1 < (univ : Finset I).card := by simpa
  obtain ⟨i,_,j,_,hj⟩ := one_lt_card.mp hh
  exact hj (hv.inj ((he i).trans (he j).symm))

theorem all_three (m r : ℕ) :
    AllFit m 3 r ↔ m < 2 ∨ (2 ≤ r ∧ m < (r*3+1).choose 2) := by
  constructor
  · intro h
    rcases lt_or_ge m 2 with hm|hm
    · exact Or.inl hm
    right
    rcases hm.eq_or_lt with he|hl
    · subst m
      have hr := twice h
      refine ⟨hr,?_⟩
      rw [Nat.choose_two_right]
      have := Nat.mul_le_mul (by omega : 7 ≤ r*3+1) (by omega : 6 ≤ r*3+1-1)
      omega
    obtain ⟨hr,hh⟩ := forced hl h
    refine ⟨hr,?_⟩
    by_contra! hm
    exact (Nat.not_succ_le_self _) ((possible_pairs (by omega) (by decide : 2 ≤ 2) hm).le.trans hh)
  rintro (hm|⟨hr,hm⟩)
  · intro I _ V hn he hv
    have := enough hv hn
    omega
  exact three_upper hr hm

theorem jump (hr : 2 ≤ r) :
    AllFit ((r*3+1).choose 2-1) 3 r ∧ ¬AllFit ((r*3+1).choose 2) 3 r := by
  have hp : 0 < (r*3+1).choose 2 := Nat.choose_pos (by omega)
  have he : 2 ≤ (r*3+1).choose 2 := by
    rw [Nat.choose_two_right]
    have := Nat.mul_le_mul (by omega : 7 ≤ r*3+1) (by omega : 6 ≤ r*3+1-1)
    omega
  rw [all_three,all_three]
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCap
