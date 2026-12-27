import Mettapedia.Combinatorics.WitnessRigidity.SubsetTestRatio

/-!
# All five residue classes with a sharp uniform prefactor
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SubsetTest
open Matrix Finset EdgeRank Equiv
open scoped Classical

namespace Ratio

def index (n : ℕ) := (n+2)/5

theorem admissible (n : ℕ) : 2*index n ≤ n := by unfold index; omega

theorem bound (n : ℕ) : Bound n (index n) 16 25 := by
  let t := n / 5
  have move (i j : ℕ) (le : j ≤ i) (en : n = 5*t+i) (et : index n = t+j)
      (step : 16 * down t i j * (9*(5*t+1)) ≤ 25 * up t i j * (35*t+9)) :
      Bound n (index n) 16 25 := by
    rw [et,en]
    exact shift (multiples t) (by omega) le step
  have h : n = 5*t ∨ n = 5*t+1 ∨ n = 5*t+2 ∨ n = 5*t+3 ∨ n = 5*t+4 := by
    unfold t
    omega
  rcases h with h | h | h | h | h
  · apply move 0 0 (by decide) h (by unfold index; omega)
    norm_num [down,up,Nat.ascFactorial]
    omega
  · apply move 1 0 (by decide) h (by unfold index; omega)
    norm_num [down,up,Nat.ascFactorial]
    ring_nf
    gcongr <;> norm_num
  · apply move 2 0 (by decide) h (by unfold index; omega)
    norm_num [down,up,Nat.ascFactorial]
    ring_nf
    gcongr <;> norm_num
  · apply move 3 1 (by decide) h (by unfold index; omega)
    norm_num [down,up,Nat.ascFactorial]
    ring_nf
    gcongr <;> norm_num
  · apply move 4 1 (by decide) h (by unfold index; omega)
    norm_num [down,up,Nat.ascFactorial]
    ring_nf
    gcongr <;> norm_num

theorem clear {n t a b : ℕ} (ht : t ≤ n) (h : Bound n t a b) :
    a * 5^n * (2*t).choose t ≤ b * 4^n * n.choose t := by
  have e : (2*t).choose t * t.factorial * t.factorial = (2*t).factorial := by
    simpa [show 2*t-t = t by omega] using
      (Nat.choose_mul_factorial_mul_factorial (n := 2*t) (k := t) (by omega))
  unfold Bound at h
  rw [← e,← Nat.choose_mul_factorial_mul_factorial ht] at h
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (n-t).factorial * t.factorial * t.factorial from
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _))
  convert h using 1 <;> ring

theorem exponential {n r : ℕ} (h : n.choose (index n) ≤ r * (2*index n).choose (index n)) :
    16 * 5^n ≤ 25 * 4^n * r := by
  have le := admissible n
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (show index n ≤ 2*index n by omega))
  rw [mul_assoc (25 * 4^n)]
  exact (clear (by omega) (bound n)).trans (Nat.mul_le_mul_left _ h)

end Ratio

end Mettapedia.Combinatorics.WitnessRigidity.SubsetTest
