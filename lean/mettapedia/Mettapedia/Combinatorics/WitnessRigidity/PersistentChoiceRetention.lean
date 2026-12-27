import Mettapedia.Combinatorics.WitnessRigidity.PersistentChoiceExact
import Mathlib.Algebra.BigOperators.Fin

/-!
# The exponential advantage of persisting an internal signal

For n two-bit rounds and complementary budgets k and n-k the two
capacities sum to at least the number of possible visible histories.
Half as many negations as rounds therefore retain at least half the
full alphabet.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PersistentChoice
open Finset Priced RoundCapacity CoverChoice InversionBatches LexChains
open scoped Classical

variable {X Y W Z : Type*} {k g m n : ℕ} {a : List ℕ}

theorem scale (a : List ℕ) (g d c : ℕ) :
    total a (c*g) (c*d) = c * total a g d := by
  induction a generalizing d with
  | nil =>
    rw [total,total]
    rcases le_total g d with le | le
    · rw [min_eq_left le, min_eq_left (Nat.mul_le_mul_left c le)]
    · rw [min_eq_right le, min_eq_right (Nat.mul_le_mul_left c le)]
  | cons m a ih =>
    rw [total, total, mul_sum]
    exact sum_congr rfl fun _ _ => by rw [Nat.mul_assoc, ih]

theorem two_front (a : List ℕ) (g d : ℕ) :
    total (2::a) g d = 2 * total a g d + total a g (d * 2) := by
  rw [total, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp
  omega

def binary (n k : ℕ) := capacity (List.replicate n 2) k

theorem step (n k : ℕ) :
    binary (n+1) (k+1) = 2 * binary n (k+1) + 2 * binary n k := by
  unfold binary capacity
  rw [List.replicate_succ, two_front, pow_succ', one_mul]
  congr 1
  simpa only [mul_one] using scale (List.replicate n 2) (2^k) 1 2

theorem full (le : n ≤ k) : binary n k = 4^n := by
  induction n generalizing k with
  | zero =>
    change min (2^k) 1 = 1
    exact min_eq_right (Nat.two_pow_pos k)
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [step, ih (by omega), ih (by omega), pow_succ]
      omega

theorem complement (n k l : ℕ) (enough : n ≤ k+l) :
    4^n ≤ binary n k + binary n l := by
  induction n generalizing k l with
  | zero =>
    rw [full (Nat.zero_le k)]
    exact Nat.le_add_right _ _
  | succ n ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [full (n := n+1) (k := l) (by omega)]
      exact Nat.le_add_left _ _
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [full (n := n+1) (k := k) (by omega)]
      exact Nat.le_add_right _ _
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    have h := ih i (j+1) (by omega)
    have h' := ih (i+1) j (by omega)
    rw [step, step, pow_succ]
    omega

theorem half (k : ℕ) : 16^k ≤ 2 * capacity (List.replicate (2*k) 2) k := by
  have h := complement (2*k) k k (by omega)
  rw [pow_mul] at h
  exact h.trans_eq (two_mul _).symm

end Mettapedia.Combinatorics.WitnessRigidity.PersistentChoice
