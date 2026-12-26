import Mettapedia.Combinatorics.WitnessRigidity.PricedPeeling

/-!
# Packed truth tables for finite certificates

Each bit position tests a different subset of the input rows.
The natural numbers store truth tables, so the kernel can evaluate
many cases with the same Boolean operations. Tabulating an intermediate
function shares its values between different callers.
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.PeelTable
open Finset

def ones (n : ℕ) := (1 <<< (2^n)) - 1

def stripe (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if k = j then ones k <<< (2^k)
           else let x := stripe j k; x ||| (x <<< (2^k))

def tab (n : ℕ) (f : ℕ → ℕ) (i : ℕ) := ((List.range n).map f).getD i 0

theorem ones_bit {a n : ℕ} (h : a < 2^n) : (ones n).testBit a = true := by
  simp [ones, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, h]

theorem tab_eq {n i : ℕ} (f : ℕ → ℕ) (h : i < n) : tab n f i = f i := by
  have lt : i < ((List.range n).map f).length := by simpa
  rw [tab, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]
  simp

theorem stripe_high {a n : ℕ} (h : 2^n ≤ a) (j : ℕ) :
    (stripe j n).testBit a = false := by
  induction n generalizing a with
  | zero => simp [stripe]
  | succ n ih =>
    rw [pow_succ] at h
    have le : 2^n ≤ a-2^n := by omega
    rw [stripe]
    split
    · rw [Nat.testBit_shiftLeft]
      simp [ones, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, Nat.not_lt_of_ge le]
    · simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ih le, ih (show 2^n ≤ a by omega)]
      simp

theorem stripe_low {a n : ℕ} (h : a < 2^n) (j : ℕ) :
    (stripe j (n+1)).testBit a =
      if n = j then false else (stripe j n).testBit a := by
  rw [stripe]
  split <;> simp [Nat.testBit_shiftLeft, Nat.testBit_or, Nat.not_le_of_lt h]

theorem stripe_upper {a n : ℕ} (h : a < 2^n) (j : ℕ) :
    (stripe j (n+1)).testBit (a+2^n) =
      if n = j then true else (stripe j n).testBit a := by
  rw [stripe]
  split
  · simp [Nat.testBit_shiftLeft, ones_bit h]
  · simp [Nat.testBit_or, Nat.testBit_shiftLeft, stripe_high (Nat.le_add_left _ _)]

/-- Every input pattern occurs at some bit position. -/
theorem complete (n : ℕ) (b : ℕ → Bool) :
    ∃ a < 2^n, ∀ j < n, (stripe j n).testBit a = b j := by
  induction n with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ n ih =>
    obtain ⟨a, h, ha⟩ := ih
    cases e : b n with
    | false =>
      refine ⟨a, by rw [pow_succ]; omega, fun j hj => ?_⟩
      rw [stripe_low h]
      split
      · subst j; exact e.symm
      · exact ha j (by omega)
    | true =>
      refine ⟨a+2^n, by rw [pow_succ]; omega, fun j hj => ?_⟩
      rw [stripe_upper h]
      split
      · subst j; exact e.symm
      · exact ha j (by omega)

/-- Column n of this table records thresholds on the first n rows.
The second dimension is truncated at b. -/
def many (b : ℕ) (s : ℕ → ℕ) (one : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun k => if k = 0 then one else 0
  | n+1 => tab b fun k => if k = 0 then one else
      many b s one n k ||| (s n &&& many b s one n (k-1))

def tally (s : ℕ → ℕ) (a n : ℕ) := ((range n).filter fun i => (s i).testBit a).card

theorem many_iff {a one b k : ℕ} (s : ℕ → ℕ) (ok : one.testBit a = true) (hk : k < b)
    (n : ℕ) : (many b s one n k).testBit a = true ↔ k ≤ tally s a n := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [many, tally, ok]
  | succ n ih =>
    rw [many, tab_eq _ hk]
    cases k with
    | zero => simp [ok]
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true,
        ih hk, ih (show k < b by omega)]
      unfold tally
      rw [range_add_one, filter_insert]
      split
      · rename_i h
        rw [card_insert_of_notMem (by simp)]
        simp only [h, true_and]
        omega
      · tauto

def anyRow (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => s i ||| anyRow s i

theorem anyRow_iff (s : ℕ → ℕ) (a n : ℕ) :
    (anyRow s n).testBit a = true ↔ ∃ i < n, (s i).testBit a = true := by
  induction n with
  | zero => simp [anyRow]
  | succ n ih =>
    rw [anyRow, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨n, by omega, h⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
      · exact .inl h
      · exact .inr ⟨i, lt, h⟩

end Mettapedia.Combinatorics.WitnessRigidity.PeelTable
