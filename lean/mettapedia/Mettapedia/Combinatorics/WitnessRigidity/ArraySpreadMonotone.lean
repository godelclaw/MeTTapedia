import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadArray

/-!
# Ruling out every size below one budget with a single inequality
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


theorem volume_mono (h : m ≤ a) : volume m l ≤ volume a l :=
  sum_le_sum fun _ _ => Nat.choose_le_choose _ h

theorem Joint.mono (hj : Joint n m u d t p l) (hm : 0 < m) (h : m ≤ a) :
    Joint n a u d t p l := by
  let s := retained n a u d p
  let z := shortBudget a d t p l
  have hs : s ≤ retained n m u d p := by
    have : m*u/d ≤ a*u/d := Nat.div_le_div_right (Nat.mul_le_mul_right u h)
    unfold s retained
    omega
  have hz : shortBudget m d t p l ≤ z := Nat.mul_le_mul_left _ (volume_mono h)
  have he := Nat.mul_le_mul_left a (hj.obstruction hs hz)
  have hx := Nat.mul_le_mul_right (p*(l*(s-z))^2) h
  have hy := Nat.mul_le_mul_right (p*m*a*u^2) h
  change (p-1)*a*s^2 + p*(l*(s-z))^2 ≤ p*(a*u)^2
  apply Nat.le_of_mul_le_mul_left _ hm
  linarith

open TwoFamilies
variable [Fintype I]

theorem row_bound (hi : 2 ≤ Fintype.card I) (hu : 2 ≤ u)
    (hh : arrayMinimum I u ≤ m) (ht : m < 2^t) (hp : 0 < p) (hd : 0 < d) (l : ℕ) :
    Joint (Fintype.card I) m u d t p l := by
  obtain ⟨W,hw,he,_⟩ := array_min hi hu
  exact (optimum_bound hi hu (hh.trans_lt ht) hp hd l).mono
    (hw.rows_pos.trans_eq he) hh

theorem term_bound [Fintype J] {c : ℕ} {W : Finset (Finset I)} (hj : Fintype.card J = c+2)
    (hi : 2 ≤ Fintype.card I) (h : ArrayCovers W 2) (hu : 2 ≤ u)
    {D : Finset (Finset (I ⊕ I × J))} (he : Agrees (code J W) D 2)
    (hw : ∀ E ∈ D, E.card ≤ Fintype.card I + u*(c+1)+c) (hm : D.card ≤ m)
    (ht : m < 2^t) (hp : 0 < p) (hd : 0 < d) (l : ℕ) :
    Joint (Fintype.card I) m u d t p l :=
  row_bound hi hu ((weighted_two_iff hj hi h hu _).mp ⟨D,he,hm,hw⟩) ht hp hd l

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
