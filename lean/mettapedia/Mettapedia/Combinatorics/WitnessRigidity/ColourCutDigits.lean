import Mettapedia.Combinatorics.WitnessRigidity.ColourCutPlanes
import Mettapedia.Combinatorics.WitnessRigidity.ColourCutMasks

/-!
# Computing many dot products using natural numbers

Column j occupies b bits starting at bit b*j. A row is a single
natural number. The same unsigned linear combination of all columns
is exact provided each individual dot product fits its allocated
space. No condition is needed on the more significant columns.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.ColourCut.Packed
open Finset

def digit (b x j : ℕ) := (x >>> (b*j)) % 2^b

def combine (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => combine f n + f n

theorem combine_eq (f : ℕ → ℕ) (n : ℕ) : combine f n = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [combine]
  | succ n ih =>
    rw [combine, Fin.sum_univ_castSucc, ih]
    rfl

theorem digit_next (b x j : ℕ) : digit b x (j+1) = digit b (x / 2^b) j := by
  simp only [digit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
  rw [Nat.mul_succ, Nat.add_comm]

/-- The carry bound only needs to hold up to the requested column. -/
theorem dot (b n j : ℕ) (C R : ℕ → ℕ)
    (room : ∀ i ≤ j, (∑ k : Fin n, C k * digit b (R k) i) < 2^b) :
    digit b (combine (fun k => C k * R k) n) j =
      ∑ k : Fin n, C k * digit b (R k) j := by
  have eq (R : ℕ → ℕ) : combine (fun k => C k * R k) n =
      (∑ k : Fin n, C k * digit b (R k) 0) +
        2^b * combine (fun k => C k * (R k / 2^b)) n := by
    simp only [combine_eq, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have e := congrArg (C k * ·) (Nat.mod_add_div (R k) (2^b))
    rw [mul_add, mul_left_comm (C k) (2^b)] at e
    simpa [digit] using e.symm
  induction j generalizing R with
  | zero =>
    rw [eq, digit, Nat.mul_zero, Nat.shiftRight_zero, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (room 0 le_rfl)]
  | succ j ih =>
    rw [eq, digit_next, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (room 0 (Nat.zero_le _)), zero_add, ih]
    · simp only [digit_next]
    · intro i hi
      simpa only [digit_next] using room (i+1) (Nat.succ_le_succ hi)

def grid (b n : ℕ) := unionBits (fun j => 2^(b*j)) (List.range n)

theorem grid_bit {b n i j : ℕ} (hj : j < n) (hi : i < b) :
    (grid b n).testBit (b*j+i) = true ↔ i = 0 := by
  rw [grid, unionBits_iff]
  simp only [List.mem_range, Nat.testBit_two_pow, decide_eq_true_eq]
  constructor
  · rintro ⟨k, _, eq⟩
    by_cases le : k ≤ j
    · have := Nat.mul_le_mul_left b le
      omega
    · have h := Nat.mul_le_mul_left b (show j+1 ≤ k by omega)
      rw [Nat.mul_succ] at h
      omega
  · rintro rfl
    exact ⟨j,hj,rfl⟩

theorem separated {b x j : ℕ} (hb : 0 < b)
    (h : ∀ i < b, x.testBit (b*j+i) = true → i = 0) :
    digit b x j = if x.testBit (b*j) then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [digit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  have low : (1 : ℕ).testBit i = decide (0 = i) := by
    simpa using (Nat.testBit_two_pow (n := 0) (m := i))
  by_cases z : i = 0
  · subst i
    cases x.testBit (b*j) <;> simp [hb]
  · have zero : (decide (i < b) && x.testBit (b*j+i)) = false := by
      rw [Bool.eq_false_iff, ne_eq, Bool.and_eq_true]
      exact fun ⟨hi, ok⟩ => z (h _ (of_decide_eq_true hi) ok)
    rw [zero]
    split <;> simp [low, Ne.symm z]

end Mettapedia.Combinatorics.WitnessRigidity.ColourCut.Packed
