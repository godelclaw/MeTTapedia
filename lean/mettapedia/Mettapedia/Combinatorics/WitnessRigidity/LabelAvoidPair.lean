import Mettapedia.Combinatorics.WitnessRigidity.LabelAvoid

/-!
# Hypergeometric counts and negative correlation of avoidance events
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.LabelCover
open Finset CrossRead
open scoped Classical

noncomputable section

open Equiv

variable {Y : Type*} [Fintype Y] {S T A B : Finset Y} {x : Y}

@[simp] theorem avoiding_empty (A : Finset Y) :
    avoiding A ∅ = Fintype.card (Perm Y) := by simp [avoiding,avoids]

theorem avoid_choose (A S : Finset Y) :
    avoiding A S * (Fintype.card Y).choose S.card =
      Fintype.card (Perm Y) * (Fintype.card Y - A.card).choose S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [card_insert_of_notMem hx]
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos S.card)
    rw [mul_assoc,Nat.choose_succ_right_eq,mul_assoc (Fintype.card (Perm Y)),
      Nat.choose_succ_right_eq,← mul_assoc (Fintype.card (Perm Y)),← ih,
      mul_comm ((Fintype.card Y).choose _),← mul_assoc,avoid_step A hx]
    ring

theorem remaining_ineq (m s a b : ℕ) :
    (m - (a+b) - s) * (m-s) ≤ (m-a-s) * (m-b-s) := by
  by_cases h : s + a + b ≤ m
  · set c := m - (a+b) - s
    rw [show m - s = c+a+b by omega,show m-a-s = c+b by omega,
      show m-b-s = c+a by omega]
    nlinarith
  rw [show m - (a+b) - s = 0 by omega,zero_mul]
  exact Nat.zero_le _

theorem avoid_pair (hab : Disjoint A B) (S : Finset Y) :
    avoiding (A ∪ B) S * Fintype.card (Perm Y) ≤ avoiding A S * avoiding B S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    let m := Fintype.card Y - S.card
    have hp : 0 < m := by
      have hh := card_le_univ (insert x S)
      rw [card_insert_of_notMem hx] at hh
      exact Nat.sub_pos_of_lt hh
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp hp)
    let k := Fintype.card (Perm Y)
    have h := remaining_ineq (Fintype.card Y) S.card A.card B.card
    calc
      _ = (avoiding (A ∪ B) (insert x S) * m) * k * m := by ring
      _ = (avoiding (A ∪ B) S * k) * ((Fintype.card Y - (A.card+B.card) - S.card) * m) := by
        unfold m
        rw [avoid_step _ hx,card_union_of_disjoint hab]
        ring
      _ ≤ _ := (Nat.mul_le_mul ih h).trans_eq (by
        unfold m
        rw [mul_mul_mul_comm (avoiding A (insert x S)),avoid_step _ hx,avoid_step _ hx]
        ring)

end

end Mettapedia.Combinatorics.WitnessRigidity.LabelCover
