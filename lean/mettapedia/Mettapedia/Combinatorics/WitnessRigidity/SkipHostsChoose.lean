import Mettapedia.Combinatorics.WitnessRigidity.SkipHostsSwitch

/-!
# An integer binomial bound for summing the local failure events
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipHosts
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask SkipSparse SkipLoad SkipProgram
open scoped Classical

variable {V A : Type*}

noncomputable section


theorem power_le (s : ℕ) : s^s ≤ 4^s * s.factorial := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos s)
  have he := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right s s)
  rw [Nat.add_sub_cancel_left] at he
  calc
    _ ≤ s.factorial * (s+1)^s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ ≤ (s+s).factorial := Nat.factorial_mul_pow_le_factorial
    _ = _ := he.symm
    _ ≤ 2^(s+s) * s.factorial * s.factorial :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))
    _ = _ := by rw [← two_mul,pow_mul];ring

theorem choose_le (m s : ℕ) :
    (m+m).choose s * s^s ≤ (8*m)^s := by
  have hh := Nat.descFactorial_le_pow (m+m) s
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hh
  calc
    _ ≤ (m+m).choose s * (4^s * s.factorial) := Nat.mul_le_mul_left _ (power_le _)
    _ = 4^s * (s.factorial * (m+m).choose s) := by ring
    _ ≤ 4^s * (m+m)^s := Nat.mul_le_mul_left _ hh
    _ = _ := by rw [← mul_pow];congr 1;ring

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipHosts
