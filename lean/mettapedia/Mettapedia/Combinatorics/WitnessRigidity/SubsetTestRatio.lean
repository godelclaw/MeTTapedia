import Mettapedia.Combinatorics.WitnessRigidity.SubsetTestCount

/-!
# An elementary lower envelope for the binomial ratio
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SubsetTest
open Matrix Finset EdgeRank Equiv
open scoped Classical

namespace Ratio

/-- Compare the ratio n! t! / ((n-t)! (2t)!) to (a/b) (5/4)^n. -/
def Bound (n t a b : ℕ) :=
  a * (5^n * (n-t).factorial * (2*t).factorial) ≤ b * (4^n * n.factorial * t.factorial)

def up (t i j : ℕ) := 4^i * (5*t+1).ascFactorial i * (t+1).ascFactorial j

def down (t i j : ℕ) := 5^i * (4*t+1).ascFactorial (i-j) * (2*t+1).ascFactorial (2*j)

theorem shift {t i j a b c e : ℕ} (h : Bound (5*t) t a b) (ha : 0 < a) (le : j ≤ i)
    (step : c * down t i j * b ≤ e * up t i j * a) :
    Bound (5*t+i) (t+j) c e := by
  let L := 5^(5*t) * (4*t).factorial * (2*t).factorial
  let R := 4^(5*t) * (5*t).factorial * t.factorial
  unfold Bound at h ⊢
  rw [show 5*t-t = 4*t by omega] at h
  change a * L ≤ b * R at h
  rw [show 5*t+i-(t+j) = 4*t+(i-j) by omega,mul_add 2 t j,
    ← Nat.factorial_mul_ascFactorial (4*t) (i-j),
    ← Nat.factorial_mul_ascFactorial (2*t) (2*j),
    ← Nat.factorial_mul_ascFactorial (5*t) i,
    ← Nat.factorial_mul_ascFactorial t j,pow_add,pow_add]
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    _ = c * down t i j * (a * L) := by unfold down L; ring
    _ ≤ c * down t i j * (b * R) := Nat.mul_le_mul_left _ h
    _ = c * down t i j * b * R := by ring
    _ ≤ e * up t i j * a * R := Nat.mul_le_mul_right _ step
    _ = _ := by unfold up R; ring

theorem increment (t : ℕ) :
    (35*(t+1)+9) * down t 5 1 * (9*(5*t+1)) ≤ 9*(5*(t+1)+1) * up t 5 1 * (35*t+9) := by
  norm_num [down,up,Nat.ascFactorial]
  ring_nf
  gcongr <;> norm_num

theorem multiples (t : ℕ) : Bound (5*t) t (35*t+9) (9*(5*t+1)) := by
  induction t with
  | zero => unfold Bound; decide
  | succ t ih =>
    rw [Nat.mul_succ]
    exact shift ih (by omega) (by decide : 1 ≤ 5) (increment t)

end Ratio

end Mettapedia.Combinatorics.WitnessRigidity.SubsetTest
