import Mettapedia.Combinatorics.WitnessRigidity.AnchorGraphMultiple

/-!
# A finite upper bound with logarithmic overhead on every power
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
open Finset CrossRead
open scoped Classical

noncomputable section

open scoped BigOperators

variable {Y A K : Type*} {R : Y → Y → Prop} {a b k r : ℕ} {S : Y → Finset K}

theorem batch {n : ℕ} (hn : 0 < n) (ha : a ≤ n) (hb : n ≤ b*a) :
    2*(n-a)^b ≤ n^b := by
  let m := n-a
  have he : n = m+a := (Nat.sub_add_cancel ha).symm
  have aux (j : ℕ) : (n+j*a)*m^j ≤ n*n^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,pow_succ,← mul_assoc n (n^j) n]
      apply le_trans _ (Nat.mul_le_mul_right n ih)
      rw [Nat.succ_mul,he]
      nlinarith only [Nat.zero_le ((j+1)*a*a*m^j)]
  apply le_of_mul_le_mul_left _ hn
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (by omega : n*2 ≤ n+b*a)).trans (aux b)

theorem half_power {n : ℕ} (hn : 0 < n) (ha : a ≤ n) (hb : n ≤ b*a) (hr : k < 2^r) :
    k * (n-a)^(b*r) < n^(b*r) := by
  rw [pow_mul,pow_mul]
  have hp := Nat.pow_le_pow_left (batch hn ha hb) r
  by_cases he : ((n-a)^b)^r = 0
  · rw [he,mul_zero]
    exact pow_pos (pow_pos hn _) _
  rw [mul_pow] at hp
  exact (Nat.mul_lt_mul_of_pos_right hr (Nat.pos_of_ne_zero he)).trans_le hp

variable [Fintype Y] [Nonempty Y] [Fintype K] [Nonempty K]

theorem Multiple.logarithmic (h : Multiple R a S)
    (hb : Fintype.card K ≤ b * a) (hr : Fintype.card Y < 2 ^ r) :
    ∃ f : Y → Fin (b*r), Proper R f := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact h.round (half_power Fintype.card_pos ((h.1 y).trans (card_le_univ _)) hb hr)

theorem Multiple.repeated (h : Multiple R a S) (A : Type*) [Fintype A]
    (hb : Fintype.card K ^ Fintype.card A ≤ b * a ^ Fintype.card A)
    (hr : Fintype.card Y ^ Fintype.card A < 2 ^ r) :
    ∃ f : (A → Y) → Fin (b*r), Proper (Power A R) f :=
  (h.power A).logarithmic (by simpa using hb) (by simpa using hr)

end

end Mettapedia.Combinatorics.WitnessRigidity.AnchorGraph
