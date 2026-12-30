import Mettapedia.Combinatorics.WitnessRigidity.ArrayBandAverage

/-!
# Few columns share half the tests of a fixed column
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable {G H : Finset I} {Z : I → Finset J} {X Y : Finset J}


def near (G : Finset I) (Z : I → Finset J) (i : I) (l : ℕ) :=
  G.filter fun j => (Z i \ Z j).card < 2*l^2

theorem overlap_bound (hw : ∀ x, degree G Z x ≤ u) (X : Finset J) :
    ∑ i ∈ G, (X ∩ Z i).card ≤ X.card*u := by
  have he (i) : (X ∩ Z i).card = ∑ x ∈ X, entry (Z i) x := by
    have hh : X ∩ Z i = X.filter fun x => x ∈ Z i := by ext; simp
    rw [hh,card_filter]
    rfl
  simp_rw [he]
  rw [sum_comm]
  exact (sum_le_sum (s := X) fun x _ => (degree_eq G Z x).ge.trans (hw x)).trans_eq (by simp)

theorem near_bound (hw : ∀ x, degree G Z x ≤ u) (hl : 0 < l)
    (hi : 4*l^2 ≤ (Z i).card) : (near G Z i l).card ≤ 2*u := by
  have ht (j) (hj : j ∈ near G Z i l) : (Z i).card ≤ 2*(Z i ∩ Z j).card := by
    have hh := (mem_filter.mp hj).2
    have := card_sdiff_add_card_inter (Z i) (Z j)
    omega
  have hc := sum_le_sum ht
  rw [sum_const,smul_eq_mul,← mul_sum] at hc
  have he : ∑ j ∈ near G Z i l, (Z i ∩ Z j).card ≤ (Z i).card*u :=
    (sum_le_sum_of_subset (filter_subset ..)).trans (overlap_bound hw _)
  apply le_of_mul_le_mul_right _ (show 0 < (Z i).card from
    lt_of_lt_of_le (by positivity) hi)
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayBand
