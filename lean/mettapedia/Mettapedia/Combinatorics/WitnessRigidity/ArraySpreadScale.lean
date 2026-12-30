import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mettapedia.Combinatorics.WitnessRigidity.ArraySpreadMonotone

/-!
# A rescaled finite obstruction with both truncation losses visible
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
open Finset Module
open scoped Classical

noncomputable section

variable {I J K : Type} {S T U V W X Y : Finset J} {i j : I} {x y : J}
variable {d n m t k r a b h l q p u v s : ℕ} {G H A B : Finset I} {Z F : I → Finset J}


open Real Filter Topology
variable {x y a c α β D C : ℝ} {M N W : ℕ → ℕ} {X Y : ℕ → ℝ}


theorem retained_mul (hd : 0 < d) (hu : p*(m*u) ≤ d*n) :
    (p-2)*n ≤ p*retained n m u d p := by
  have hh : p*(m*u/d) ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left p (Nat.mul_div_le _ _)).trans hu
  unfold retained
  rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_sub]
  have := Nat.mul_div_le n p
  omega

theorem Joint.scale (h : Joint n m u d t p l) (hd : 0 < d)
    (hu : p*(m*u) ≤ d*n) (hz : p*shortBudget m d t p l ≤ n) :
    (p-1)*m*((p-2)*n)^2 + p*(l*((p-3)*n))^2 ≤ p*(p*(m*u))^2 := by
  have hh := retained_mul hd hu
  have he : (p-3)*n ≤ p*(retained n m u d p-shortBudget m d t p l) := by
    rw [Nat.sub_mul,Nat.mul_sub]
    rw [Nat.sub_mul] at hh
    omega
  apply le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh 2))
    (Nat.mul_le_mul_left p (Nat.pow_le_pow_left (Nat.mul_le_mul_left l he) 2)))
  unfold Joint at h
  dsimp only at h
  linarith [Nat.mul_le_mul_left (p^2) h]

end

end Mettapedia.Combinatorics.WitnessRigidity.ArraySpread
