import Mettapedia.Combinatorics.WitnessRigidity.RoundCapacityExact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Optimizing the product under an integral read budget

An exponential majorant touches the sequence b + 1 in two adjacent
places. Multiplication gives the exact integer optimum and detects
all equality cases, including zero-sized batches.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.RoundCapacity
open Finset Priced Disclosure
open scoped Classical

variable {X Y V W I : Type*} {n m k : ℕ}

/-- The factor between the two adjacent values. -/
def ratio (q : ℕ) : ℚ := (q + 2 : ℚ) / (q + 1 : ℚ)

theorem ratio_gt (q : ℕ) : 1 < ratio q := by
  unfold ratio
  rw [lt_div_iff₀ (by positivity)]
  linarith

theorem ratio_pos (q : ℕ) : 0 < ratio q := lt_trans zero_lt_one (ratio_gt q)

def relative (q m : ℕ) : ℚ := (m + 1 : ℚ) / ratio q ^ m

theorem relative_pos (q m : ℕ) : 0 < relative q m :=
  div_pos (by positivity) (pow_pos (ratio_pos q) m)

theorem step (q m : ℕ) :
    (relative q (m + 1) - relative q m) * ratio q ^ (m + 1) * (q + 1 : ℚ) =
      (q : ℚ) - m := by
  have pos := ratio_pos q
  unfold relative
  rw [sub_mul, div_mul_cancel₀ _ (pow_pos pos _).ne', pow_succ, ← mul_assoc,
    div_mul_cancel₀ _ (pow_pos pos _).ne']
  push_cast
  unfold ratio
  field_simp
  ring

theorem early {q m : ℕ} (h : m < q) : relative q m < relative q (m+1) := by
  by_contra! h'
  have le := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') (pow_pos (ratio_pos q) (m + 1)).le)
    (show (0 : ℚ) ≤ q + 1 by positivity)
  rw [step] at le
  exact (sub_pos.mpr (Nat.cast_lt.mpr h)).not_ge le

theorem late {q m : ℕ} (h : q < m) : relative q (m+1) < relative q m := by
  by_contra! h'
  have le := mul_nonneg (mul_nonneg (sub_nonneg.mpr h') (pow_pos (ratio_pos q) (m + 1)).le)
    (show (0 : ℚ) ≤ q + 1 by positivity)
  rw [step] at le
  exact (sub_neg.mpr (Nat.cast_lt.mpr h)).not_ge le

theorem adjacent (q : ℕ) : relative q (q+1) = relative q q := by
  have e := step q q
  rw [sub_self, mul_eq_zero] at e
  have h := e.resolve_right (by positivity)
  rw [mul_eq_zero] at h
  exact sub_eq_zero.mp (h.resolve_right (pow_pos (ratio_pos q) _).ne')

theorem left_of_peak {m q : ℕ} (h : m < q) : relative q m < relative q q := by
  have aux : ∀ i, i ≤ q → relative q i ≤ relative q q := by
    intro i le
    induction le using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih => exact (early hj).le.trans ih
  exact (early h).trans_le (aux _ h)

theorem right_of_peak {m q : ℕ} (h : q + 1 < m) : relative q m < relative q q := by
  have aux : ∀ i, q + 1 ≤ i → relative q i ≤ relative q q := by
    intro i le
    induction i, le using Nat.le_induction with
    | base => exact (adjacent q).le
    | succ j hj ih => exact (late hj).le.trans ih
  cases m with
  | zero => omega
  | succ i =>
    have hi : q + 1 ≤ i := by omega
    exact (late hi).trans_le (aux i hi)

/-- Discrete supporting exponential with equality precisely in the two
adjacent degrees. -/
theorem peak (q m : ℕ) :
    relative q m ≤ relative q q ∧ (relative q m = relative q q ↔ m = q ∨ m = q + 1) := by
  by_cases h : m < q
  · have lt := left_of_peak h
    exact ⟨lt.le, iff_of_false lt.ne (by omega)⟩
  by_cases h' : q + 1 < m
  · have lt := right_of_peak h'
    exact ⟨lt.le, iff_of_false lt.ne (by omega)⟩
  have e : m = q ∨ m = q + 1 := by omega
  have eq : relative q m = relative q q := by
    rcases e with rfl | rfl
    · rfl
    · exact adjacent _
  exact ⟨eq.le, iff_of_true eq e⟩

end Mettapedia.Combinatorics.WitnessRigidity.RoundCapacity
