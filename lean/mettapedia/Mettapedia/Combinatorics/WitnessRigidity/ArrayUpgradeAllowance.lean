import Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgradeExcess

/-!
# Paying for all columns and their pooled remainders
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
open Finset
open scoped Classical

noncomputable section

open TwoFamilies ArraySpread

variable {I J K : Type} {S T U : Finset I} {V A B R : Finset (Finset I)} {i j : I}
variable {u n m b k d t w : ℕ}


theorem combined_cost {e : ℕ} (h : 2*e^2+2*n^2 ≤ 2*m*u^2+n*u)
    (hn : n ≤ b*u) (hb : 2*m ≤ b^2) : n+e ≤ (b+1)*u := by
  have hc : (n+e)^2 ≤ ((b+1)*u)^2 := by
    have hh : 2*n*e ≤ n^2+e^2 := by nlinarith [sq_nonneg ((n:ℤ)-e)]
    have hk := Nat.mul_le_mul_right (u^2) hb
    have hl := Nat.mul_le_mul_right u hn
    linarith [Nat.zero_le (b*u^2),Nat.zero_le (u^2)]
  exact le_of_not_gt fun h' => hc.not_gt (Nat.pow_lt_pow_left h' (by decide))

variable [Fintype I]

theorem allocation (h : Recognizes V u) (hu : 0 < u) (hb : 2*V.card ≤ b^2) :
    ∃ A S, Partial V (univ \ S) u A ∧ A.card*u+2*S.card ≤ (b+1)*u := by
  obtain ⟨d,hn,hd⟩ := h.floor_weight hu
  have he (i j) (hh : Deficit V i j) : excess V d i ≠ excess V d j := by
    have hl := h.rank_lt hh
    have := hd i
    unfold excess
    omega
  obtain ⟨A,S,ha,hk⟩ := pool (excess_lt V d) hu he
  exact ⟨A,S,ha,hk.trans
    (combined_cost (loss_budget h hn hd) (h.bound (by omega : V.card ≤ b^2)) hb)⟩

theorem pooled (h : Recognizes V u) (hu : 0 < u)
    (ht : 0 < t) (hm : V.card ≤ t^3) (hb : 2*V.card ≤ b^2) :
    ∃ B, Repairs V B ∧ (∀ T ∈ B, T.card ≤ u) ∧ B.card < b+1+6*t := by
  obtain ⟨A,S,ha,hA⟩ := allocation h hu hb
  obtain ⟨B,hb,hB⟩ := two_digits h S hu ht hm
  refine ⟨_,hb.combine ha,(hb.join ha).small,?_⟩
  apply lt_of_mul_lt_mul_right' (a := u)
  apply lt_of_le_of_lt (Nat.mul_le_mul_right u (card_union_le ..))
  linarith

end

end Mettapedia.Combinatorics.WitnessRigidity.ArrayUpgrade
