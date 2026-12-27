import Mettapedia.Combinatorics.WitnessRigidity.BlockLiftPower

/-!
# Signed weights for the zero coordinates of a Boolean string
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.CubePrice
open Finset IntervalBoxes
open scoped Classical

variable {k : ℤ}

/-- Point weight for a string with d zeros. -/
def point (k : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => k - k^2
  | d+2 => k * point k d - point k (d+1)

/-- Forcing b zeros and leaving c coordinates free. -/
def value (k : ℤ) (b : ℕ) : ℕ → ℤ
  | 0 => point k b
  | c+1 => value k b c + value k (b+1) c

theorem step (k : ℤ) (b c : ℕ) :
    value k b (c+1) = value k b c + value k (b+1) c := by rw [value]

theorem pair (k : ℤ) (b c : ℕ) :
    value k (b+1) (c+1) = k * value k b c := by
  induction c generalizing b with
  | zero =>
    rw [value,value,value,value,point]
    ring
  | succ c ih =>
    rw [step k (b+1) (c+1),ih b,ih (b+1),step k b c,mul_add]

theorem balanced (k : ℤ) (b : ℕ) : value k b b = k^b := by
  induction b with
  | zero => simp [value,point]
  | succ b ih => rw [pair,ih,pow_succ']

theorem all_free (k : ℤ) (c : ℕ) :
    value k 0 (c+2) = value k 0 (c+1) + k * value k 0 c := by
  rw [step k 0 (c+1),pair k 0 c]

theorem small (c : ℕ) :
    value 2 0 c = 1 ∧ value 2 0 (c+1) = -1 ∨
    value 2 0 c = -1 ∧ value 2 0 (c+1) = 1 := by
  induction c with
  | zero => left; norm_num [value,point]
  | succ c ih =>
    rw [all_free 2 c]
    omega

theorem negative (hk : 3 ≤ k) (c : ℕ) :
    value k 0 (c+1) ≤ 0 ∧ value k 0 (c+2) ≤ 0 := by
  induction c with
  | zero =>
    constructor <;> norm_num [value,point] <;> nlinarith
  | succ c ih =>
    refine ⟨ih.2,?_⟩
    rw [all_free k (c+1)]
    exact add_nonpos ih.2 (mul_nonpos_of_nonneg_of_nonpos (by omega) ih.1)

end Mettapedia.Combinatorics.WitnessRigidity.CubePrice
