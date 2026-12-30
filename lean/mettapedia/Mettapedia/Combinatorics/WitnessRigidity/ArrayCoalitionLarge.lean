import Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalitionAutomatic

/-!
# Sufficiently large pair covers of bounded excess need no extension
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread ArrayUpgrade ArrayBand

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w p r l s q a g : ℕ}

variable [Fintype I]


omit [Fintype I] in
theorem enough (hk : 2 ≤ k) (hn : k*(k*(s+2)) < n) :
    k*(s+2) ≤ base n k := by
  have hh : n-1 ≤ (k-1)*base n k :=
    (ceilDiv_le_iff_le_mul (by omega : 0 < k-1)).mp le_rfl
  apply le_of_mul_le_mul_left _ (by omega : 0 < k)
  exact (le_trans (show k*(k*(s+2)) ≤ n-1 by omega) hh).trans
    (Nat.mul_le_mul_right _ (Nat.sub_le ..))

omit [Fintype I] in
theorem directed_room (hk : 2 ≤ k) (hn : k*(k*(s+2)) < n) :
    4+(k-2)*(2*base n k+s) < 2*n := by
  have hh := rounding (n-1) (by omega : 0 < k-1)
  change (k-1)*base n k < _ at hh
  rw [show k-1 = k-2+1 by omega] at hh
  have ht := enough hk hn
  have he := Nat.mul_le_mul_right (s+2) (show (k-2)+2 ≤ k by omega)
  linarith [Nat.sub_le n 1, Nat.zero_le s, Nat.zero_le (k-2), Nat.zero_le ((k-2)*s)]

theorem Budget.large (h : Budget V k (base (Fintype.card I) k) s)
    (hn : k*(k*(s+2)) < Fintype.card I) : ArrayCovers V 2 := by
  have hk := h.valid
  have hl := enough hk hn
  have ht : k*(s+2) < Fintype.card I :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hn
  have hp : 1 ≤ base (Fintype.card I) k := by nlinarith
  refine h.automatic (by nlinarith) (directed_room hk hn) ?_
  have hh := sum_le_sum (s := univ) (fun i _ => h.degree i)
  rw [sum_const,card_univ,smul_eq_mul] at hh
  apply lt_of_mul_lt_mul_left (a := k)
  apply lt_of_lt_of_le _ (hh.trans (total V h.cap))
  linarith [Nat.mul_lt_mul_of_pos_right ht hp,
    Nat.mul_le_mul_left (k*s) hp]
  exact Nat.zero_le _

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayCoalition
