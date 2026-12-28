import Mettapedia.Combinatorics.WitnessRigidity.BooleanSliceRadius
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log

/-!
# Explicit conversion of the mask budget to an exponent bound
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
open Finset MvPolynomial
open scoped Classical

variable {V : Type*} {R : Type*} [CommRing R]

noncomputable section

variable {S T U : Set (MvPolynomial V R)} {f g : MvPolynomial V R} {n m k : ℕ}

variable [DecidableEq V] {t u : Finset V}

open SignedMarginal

variable [Fintype V] {F : Visible V}

open Equiv

variable {P : MvPolynomial (V × V) R} {A : Visible (V × V)}

variable {a c r : ℕ}

theorem ball_bound (hm : 4 ≤ m) (r : ℕ) : ball (m*m) r ≤ m^(3*r) := by
  have hp : 0 < m := by omega
  have hh (j) (hj : j ∈ range (r+1)) :
      (m*m).choose j * 2^j ≤ (m*m*2)^r := by
    have := mem_range.mp hj
    exact (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)).trans
      ((Nat.mul_pow _ _ _).symm.le.trans (Nat.pow_le_pow_right (by positivity) (by omega)))
  have he := sum_le_card_nsmul _ _ _ hh
  rw [card_range,smul_eq_mul] at he
  apply he.trans
  rw [Nat.pow_mul]
  have ha : r+1 ≤ 2^r := Nat.lt_two_pow_self
  apply (Nat.mul_le_mul_right _ ha).trans
  rw [← Nat.mul_pow]
  apply Nat.pow_le_pow_left
  rw [show 2*(m*m*2) = m^2*4 by ring,show m^3 = m^2*m by ring]
  exact Nat.mul_le_mul_left _ hm

theorem shared_bound (hm : 4 ≤ m) (ha : a ≤ r*Nat.log 2 m) : 2^a ≤ m^r := by
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) ha).trans
  rw [Nat.mul_comm,Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _

theorem fee_bound (hm : 16 ≤ m) : fee m ≤ m^3 := by
  rw [fee]
  calc
    _ ≤ (2*m)*(5*m) := Nat.mul_le_mul (by omega) (by omega)
    _ = m^2*10 := by ring
    _ ≤ m^2*m := Nat.mul_le_mul_left _ (by omega)
    _ = m^3 := by ring

theorem budget_bound (hm : 16 ≤ m) (hn : n ≤ m^c) (ha : a ≤ r*Nat.log 2 m) :
    budget (m*m) m n r a ≤ m^(4*r+c+4) := by
  have h₁ := Nat.mul_le_mul (ball_bound (show 4 ≤ m by omega) r) (shared_bound (by omega) ha)
  rw [← Nat.pow_add,show 3*r+r = 4*r by omega] at h₁
  have h₂ : n+9 ≤ 10*m^c := by
    have : 0 < m^c := Nat.pow_pos (by omega)
    omega
  have h₃ := Nat.mul_le_mul h₁ h₂
  rw [← mul_assoc,mul_comm _ 10,mul_assoc 10,← Nat.pow_add] at h₃
  have h₄ : 10*m^(4*r+c)+1 ≤ m^(4*r+c+1) := by
    rw [pow_succ]
    have : 0 < m^(4*r+c) := Nat.pow_pos (by omega)
    have := Nat.mul_le_mul_left (m^(4*r+c)) hm
    omega
  unfold budget
  rw [show 4*r+c+4 = (4*r+c+1)+3 by omega,pow_add _ _ 3]
  exact Nat.mul_le_mul ((Nat.add_le_add_right h₃ 1).trans h₄) (fee_bound hm)

end

end Mettapedia.Combinatorics.WitnessRigidity.BooleanSlice
