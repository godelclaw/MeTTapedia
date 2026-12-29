import Mettapedia.Combinatorics.WitnessRigidity.SkipHostsChoose
import Mettapedia.Combinatorics.WitnessRigidity.BoundedSample

/-!
# Integer estimates for a bounded selective family
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
open Finset CrossRead SkipHosts
open scoped Classical

noncomputable section

variable {M B a d s j m : ℕ}


theorem binomial (M s : ℕ) : M.choose s * s^s ≤ (4*M)^s := by
  have hh := Nat.descFactorial_le_pow M s
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hh
  calc
    _ ≤ M.choose s * (4^s * s.factorial) := Nat.mul_le_mul_left _ (power_le _)
    _ = 4^s * (s.factorial * M.choose s) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left (4^s) hh).trans_eq (mul_pow _ _ _).symm

theorem small_image (hj : 2*j ≤ s) (hb : j ≤ B) :
    (B.choose j * j^s)^2 ≤ (2*s)^s * B^s := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hj
  have he : B.choose j * j^s ≤ (4*B)^j * j^j * j^k := by
    rw [hk,two_mul,pow_add,pow_add,← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (binomial _ _))
  have hl : 4*B*j ≤ 2*s*B := by
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  have hr : j^2 ≤ 2*s*B := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) hb
  calc
    _ ≤ ((4*B)^j * j^j * j^k)^2 := Nat.pow_le_pow_left he _
    _ = (4*B*j)^(2*j) * (j^2)^k := by rw [← mul_pow,mul_pow _ (j^k),← pow_mul,
      mul_comm j 2,← pow_mul, mul_comm k 2, pow_mul j 2]
    _ ≤ (2*s*B)^(2*j) * (2*s*B)^k :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hl _) (Nat.pow_le_pow_left hr _)
    _ = _ := by rw [← pow_add,← hk,mul_pow]

/-- The extra rounds d beyond the first two pay for the largest
set size a. No division or square roots enter the test. -/
def Enough (M B a d : ℕ) := (16*M)^2 * (2*a)^d ≤ B^(d+2)

theorem Enough.each (h : Enough M B a d) (hs : s ≤ a) :
    (8*M)^2 * (2*s)^(d+2) ≤ s^2 * B^(d+2) := by
  rw [pow_add,mul_left_comm,show (8*M)^2 * (2*s)^2 = s^2 * (16*M)^2 by ring]
  unfold Enough at h
  have he := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hs) d
  calc
    _ = s^2 * ((16*M)^2 * (2*s)^d) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ he).trans h)

end

end Mettapedia.Combinatorics.WitnessRigidity.BoundedSelection
