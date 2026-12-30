import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandCollisions

/-!
# Consecutive blocks and containment in the projected order
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {G H : Finset I} {Z : I → Finset J} {X Y : Finset J}


theorem adjacent {x y : ℕ} (hw : 0 < w) (hxy : x ≤ y) (hy : y ≤ x+b)
    (hc : b ≤ y%w) : x/w = y/w := by
  apply le_antisymm (Nat.div_le_div_right hxy)
  rw [Nat.le_div_iff_mul_le hw,mul_comm]
  have := Nat.mod_add_div y w
  omega

theorem narrow {x y : ℕ} (hw : 0 < w) (he : (x+a)/w = (y+a)/w) :
    x < y+w ∧ y < x+w := by
  have hh := Nat.mod_add_div (x+a) w
  rw [he] at hh
  have := Nat.mod_add_div (y+a) w
  have := Nat.mod_lt (x+a) hw
  have := Nat.mod_lt (y+a) hw
  omega

theorem aligned (X : Finset I) (hs : S ⊆ T) (ht : T.card ≤ S.card+b) :
    count X S ≤ count X T ∧ count X T ≤ count X S + b := by
  have hh : X ∩ T ⊆ (X ∩ S) ∪ (T \ S) := by
    intro i hi
    by_cases h : i ∈ S
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hi).1,h⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hi).2,h⟩)
  have hc := (card_le_card hh).trans (card_union_le ..)
  rw [card_sdiff_of_subset hs] at hc
  exact ⟨card_le_card (inter_subset_inter (Subset.refl _) hs),
    hc.trans (Nat.add_le_add_left (by omega) _)⟩

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
