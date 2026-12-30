import Mathlib.Order.Interval.Finset.Fin
import Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchorSquares

/-!
# Counting masks with restrictions on an arbitrary subset of digits
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {h e v : ℕ}

variable {D E : Finset (Fin r)} {x y : Mask r l}


def box (D : Finset (Fin r)) (l s : ℕ) : Finset (Mask r l) :=
  univ.filter fun x => ∀ j ∈ D, (x j).val < s

theorem mem_box : x ∈ box D l s ↔ ∀ j ∈ D, (x j).val < s := by simp [box]

theorem smaller (D : Finset (Fin r)) (l) (hh : s ≤ t) : box D l s ⊆ box D l t :=
  fun _ h => mem_box.mpr fun j hj => lt_of_lt_of_le (mem_box.mp h j hj) hh

theorem box_count (D : Finset (Fin r)) (hs : s < l) :
    (box D l s).card*l^D.card = l^r*s^D.card := by
  let f := fun j : Fin r => if j ∈ D then Iio (⟨s,hs⟩ : Fin l) else univ
  have he : box D l s = Fintype.piFinset f := by
    ext x
    rw [mem_box,Fintype.mem_piFinset]
    simp only [f]
    constructor
    · intro h j
      split_ifs with hj
      · exact mem_Iio.mpr (h j hj)
      exact mem_univ _
    intro h j hj
    change x j < (⟨s,hs⟩ : Fin l)
    exact mem_Iio.mp (by simpa [hj] using h j : x j ∈ Iio (⟨s,hs⟩ : Fin l))
  rw [he,Fintype.card_piFinset]
  have hc (z : ℕ) : z^D.card = ∏ j : Fin r, if j ∈ D then z else 1 :=
    by rw [prod_ite_mem_eq,prod_const]
  have hl : l^r = ∏ _j : Fin r, l := by simp
  rw [hc l,hc s,hl,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  by_cases hj : j ∈ D <;> simp [f,hj,mul_comm]

theorem layer_count (D : Finset (Fin r)) (ht : t < l) (hst : s ≤ t) :
    (box D l t \ box D l s).card*l^D.card + l^r*s^D.card = l^r*t^D.card := by
  rw [← box_count D (hst.trans_lt ht),← box_count D ht,← add_mul,
    card_sdiff_add_card_eq_card (smaller _ _ hst)]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayAnchor
