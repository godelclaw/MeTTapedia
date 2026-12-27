import Mettapedia.Combinatorics.WitnessRigidity.FractionalSearchCeiling
import Mathlib.Algebra.BigOperators.Fin

/-!
# A compact test for equality of incidence vectors

The check at base one is a bound on every coordinate. Together with
one equality in a larger base it rules out every carry.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ProfileTiling
open Finset FractionalSearch
open scoped Classical

noncomputable section

def value {n : ℕ} (b : ℕ) (u : Fin n → ℕ) := ∑ i, u i * b ^ i.val

theorem next {n : ℕ} (b : ℕ) (u : Fin (n+1) → ℕ) :
    value b u = u 0 + b * value b (fun i : Fin n => u i.succ) := by
  unfold value
  rw [Fin.sum_univ_succ,mul_sum]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem unique {n b : ℕ} {u v : Fin n → ℕ} (pos : 0 < b)
    (hu : ∀ i, u i < b) (hv : ∀ i, v i < b) (e : value b u = value b v) : u = v := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    rw [next,next b v] at e
    have h := congrArg (· % b) e
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hu _),Nat.mod_eq_of_lt (hv _)] at h
    rw [h] at e
    have tail := ih (u := fun i => u i.succ) (v := fun i => v i.succ)
      (fun i => hu _) (fun i => hv _) (Nat.mul_left_cancel pos (Nat.add_left_cancel e))
    funext i
    exact Fin.cases h (fun j => congrFun tail j) i

theorem sound {n b : ℕ} {u v : Fin n → ℕ}
    (hu : value 1 u < b) (hv : value 1 v < b) (e : value b u = value b v) : u = v := by
  have sm (w : Fin n → ℕ) (h : value 1 w < b) (i : Fin n) : w i < b := by
    simp [value] at h
    exact lt_of_le_of_lt (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)) h
  exact unique ((Nat.zero_le _).trans_lt hu) (sm u hu) (sm v hv) e

def tally (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => tally f k + f k

theorem tally_eq (f : ℕ → ℕ) (n : ℕ) : tally f n = ∑ i : Fin n, f i.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally,ih,sum_range_succ]

end

end Mettapedia.Combinatorics.WitnessRigidity.ProfileTiling
