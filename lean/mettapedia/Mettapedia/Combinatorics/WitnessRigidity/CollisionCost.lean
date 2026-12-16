import Mathlib.Data.Nat.Log
import Mettapedia.Combinatorics.WitnessRigidity.BalancedScores

/-!
# Majorization, collision counts and entropy

The scores are unnormalized. Divide the sum of squares by
the size of the outside cube to get expected fiber size. Divide
the logarithmic score by the same number to get the loss of
entropy in bits, since every nonempty fiber has dyadic size.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {D E : Diagram} {a b : Bool} {r : Code D.Live}
variable {d : Bool → ℕ} {m i j : ℕ}
variable {S : Statistic} {φ : ℕ → ℤ} {c : ℕ}

def overflow (t x : ℕ) : ℤ := max ((x : ℤ)-t) 0

def square (x : ℕ) : ℤ := (x : ℤ)^2

def logs (x : ℕ) : ℤ := (x : ℤ) * (Nat.log 2 x : ℤ)

theorem overflow_mono (t : ℕ) : Monotone (increment (overflow t)) := by
  apply monotone_nat_of_le_succ
  intro k
  unfold increment overflow
  rw [pow_succ 2 (k+1),pow_succ 2 k]
  push_cast
  omega

theorem inc_square (k : ℕ) : increment square k = 2 * (2:ℤ)^(2*k) := by
  unfold increment square
  push_cast
  rw [pow_succ,mul_comm 2 k,pow_mul]
  ring

theorem square_mono : Monotone (increment square) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [inc_square,inc_square,Nat.mul_add,pow_add]
  have z : 0 ≤ (2:ℤ)^(2*k) := by exact_mod_cast Nat.zero_le (2^(2*k))
  norm_num
  omega

theorem inc_logs (k : ℕ) : increment logs k = (2:ℤ)^(k+1) := by
  unfold increment logs
  rw [Nat.log_pow (by decide : 1 < 2),Nat.log_pow (by decide : 1 < 2)]
  push_cast
  rw [pow_succ]
  ring

theorem logs_mono : Monotone (increment logs) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [inc_logs,inc_logs,pow_succ 2 (k+1)]
  have z : 0 ≤ (2:ℤ)^(k+1) := by exact_mod_cast Nat.zero_le (2^(k+1))
  omega

theorem Realizes.bounds (h : Realizes c S) (m : Monotone (increment φ)) :
    best c φ ≤ S φ ∧ S φ ≤ worst c φ := by
  obtain ⟨d,r,e⟩ := realizes_iff.mp h
  exact r.bounds m e.symm

theorem Realizes.majorization (h : Realizes c S) (t : ℕ) :
    best c (overflow t) ≤ S (overflow t) ∧ S (overflow t) ≤ worst c (overflow t) :=
  h.bounds (overflow_mono t)

theorem best_odd (k : ℕ) (φ : ℕ → ℤ) :
    best (2*k+1) φ = 2 * best (2*k) φ + increment φ k := by
  rw [best,update_step,show 2*k/2 = k by omega]

theorem best_step (k : ℕ) (φ : ℕ → ℤ) :
    best (2*(k+1)) φ = 4 * best (2*k) φ + 3 * increment φ k := by
  rw [show 2*(k+1) = 2*k+1+1 by omega,best,update_step,best_odd,
    show (2*k+1)/2 = k by omega]
  ring

theorem best_square_even (k : ℕ) :
    4 * best (2*k) square = (4+3*(k:ℤ))*2^(2*k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ] at ih
    rw [best_step,inc_square,Nat.mul_add,pow_succ,pow_add,ih]
    push_cast
    ring

theorem best_square_odd (k : ℕ) :
    4 * best (2*k+1) square = (6+3*(k:ℤ))*2^(2*k+2) := by
  have h := best_square_even k
  rw [pow_succ] at h
  rw [best_odd,inc_square,pow_add]
  rw [mul_add,mul_left_comm (4:ℤ),h]
  ring

theorem worst_square (c : ℕ) :
    worst c square = ((2:ℤ)^c+1)*2^c := by
  induction c with
  | zero => rfl
  | succ k ih =>
    rw [worst,update_step,ih,inc_square,pow_succ,mul_comm 2 k,pow_mul]
    ring

theorem best_logs_even (k : ℕ) :
    best (2*k) logs = 3*((2:ℤ)^(2*k) - 2^k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [best_step,inc_logs,ih,Nat.mul_add,pow_add,pow_succ]
    ring

theorem best_logs_odd (k : ℕ) :
    best (2*k+1) logs = 3*(2:ℤ)^(2*k+1) - 2^(k+2) := by
  rw [best_odd,inc_logs,best_logs_even,pow_succ 2 (2*k),pow_succ 2 k,pow_add]
  ring

theorem worst_logs (c : ℕ) :
    worst c logs = (c:ℤ)*2^c := by
  induction c with
  | zero => rfl
  | succ k ih =>
    rw [worst,update_step,ih,inc_logs,pow_succ]
    push_cast
    ring

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
