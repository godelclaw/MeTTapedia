import Mathlib.Algebra.BigOperators.Ring.Finset
import Mettapedia.Combinatorics.WitnessRigidity.PathRepairRepeat

/-!
# Optimal time for every replication factor
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.PathRepair
open Finset
open scoped Classical
variable {n b i : ℕ} {x y z : Clock}
variable {k h : ℕ} {p : ℕ → Clock}


def ticks (n k : ℕ) := k * (2^(n+1)-1)

theorem final_time (n k : ℕ) : elapsed n (full k) = ticks n k := by
  have hh : elapsed n (full k) = k * elapsed n finish := by
    simp [elapsed,full,mul_sum]
  have hp : 1 ≤ 2^(n+1) := by exact Nat.one_le_pow _ _ (by decide)
  rw [hh,ticks,Nat.cast_mul,Nat.cast_sub hp,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
  exact congrArg ((k:ℤ) * ·) (eq_sub_of_add_eq (total n))

theorem time_bound (hs : ∀ i ≤ n, p 0 i = 0) (he : ∀ i ≤ n, p h i = full k i)
    (hm : ∀ i < h, Near n (p i) (p (i+1))) : ticks n k ≤ h := by
  have hh (i : ℕ) (hi : i ≤ h) : elapsed n (p i) ≤ (i:ℤ) := by
    induction i with
    | zero =>
      rw [elapsed,sum_eq_zero (fun j hj => hs _ (Nat.le_of_lt_succ (mem_range.mp hj)))]
      simp
    | succ i ih =>
      have h₁ := ih (by omega)
      have h₂ := (hm i hi).slow
      omega
  have ht : elapsed n (p h) = elapsed n (full k) :=
    sum_congr rfl fun i hi => he i (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [final_time] at ht
  exact_mod_cast ht.symm.trans_le (hh _ le_rfl)

theorem traverse (n : ℕ) (hk : 0 < k) :
    ∃ p : ℕ → Clock, p 0 = 0 ∧ p (ticks n k) = full k ∧
      ∀ i < ticks n k, Moves n (radius n+1) (p i) (p (i+1)) := by
  obtain ⟨m,p,hs,he,ha,ht⟩ :=
    sequence (n := n) (repeat_route n hk) (fun h => h.2.2)
  rw [final_time,show elapsed n 0 = 0 by simp [elapsed],zero_add] at ht
  have hh : ticks n k = m := by exact_mod_cast ht
  rw [hh]
  exact ⟨p,hs,he,ha⟩

theorem limits (hs : p 0 = 0) (he : p h = full k)
    (hm : ∀ i < h, Moves n b (p i) (p (i+1))) (hi : i ≤ h) (j : ℕ) (hj : j ≤ n) :
    0 ≤ p i j ∧ p i j ≤ full k j := by
  have hu (r s : ℕ) (hrs : r ≤ s) (hh : s ≤ h) : p r j ≤ p s j := by
    induction s, hrs using Nat.le_induction with
    | base => exact le_rfl
    | succ s _ ih => exact (ih (by omega)).trans ((hm s hh).2.2.ordered j hj)
  exact ⟨by simpa [hs] using hu 0 i (Nat.zero_le i) hi,
    by simpa [he] using hu i h hi le_rfl⟩

end Mettapedia.Combinatorics.WitnessRigidity.PathRepair
