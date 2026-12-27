import Mettapedia.Combinatorics.WitnessRigidity.SubsetTestEnvelope
import Mathlib.Data.Nat.Choose.Central

/-!
# The best layer is the nearest integer to n divided by five
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SubsetTest
open Matrix Finset EdgeRank Equiv
open scoped Classical

namespace Ratio

open Nat

def Weaker (n i j : ℕ) :=
  n.choose i * centralBinom j ≤ n.choose j * centralBinom i

theorem trans {n i j k : ℕ} (a : Weaker n i j) (b : Weaker n j k) : Weaker n i k := by
  unfold Weaker at *
  apply Nat.le_of_mul_le_mul_right _ (centralBinom_pos j)
  calc
    _ = n.choose i * centralBinom j * centralBinom k := by ring
    _ ≤ n.choose j * centralBinom i * centralBinom k := Nat.mul_le_mul_right _ a
    _ = n.choose j * centralBinom k * centralBinom i := by ring
    _ ≤ n.choose k * centralBinom j * centralBinom i := Nat.mul_le_mul_right _ b
    _ = _ := by ring

theorem first (n i : ℕ) :
    n.choose i * centralBinom (i+1) * (i+1) = n.choose i * centralBinom i * (4*i+2) := by
  rw [mul_assoc,mul_comm (centralBinom (i+1)),succ_mul_centralBinom_succ]
  ring

theorem second (n i : ℕ) :
    n.choose (i+1) * centralBinom i * (i+1) = n.choose i * centralBinom i * (n-i) := by
  rw [mul_right_comm,choose_succ_right_eq]
  ring

theorem climbs {n i : ℕ} (h : i < index n) : Weaker n i (i+1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos i)
  rw [first,second]
  exact Nat.mul_le_mul_left _ (by unfold index at h; omega)

theorem falls {n i : ℕ} (h : index n ≤ i) : Weaker n (i+1) i := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos i)
  rw [first,second]
  exact Nat.mul_le_mul_left _ (by unfold index at h; omega)

theorem optimal (n t : ℕ) : Weaker n t (index n) := by
  rcases le_total t (index n) with h | h
  · have aux (i : ℕ) (hi : t ≤ i) (le : i ≤ index n) : Weaker n t i := by
      induction i,hi using Nat.le_induction with
      | base => exact le_rfl
      | succ i _ ih => exact trans (ih (by omega)) (climbs le)
    exact aux _ h le_rfl
  induction t,h using Nat.le_induction with
  | base => exact le_rfl
  | succ i he ih => exact trans (falls he) ih

end Ratio

end Mettapedia.Combinatorics.WitnessRigidity.SubsetTest
